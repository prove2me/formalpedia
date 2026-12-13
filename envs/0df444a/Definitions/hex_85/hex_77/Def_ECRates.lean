-- Prove2me | Definitions.hex_85.hex_77.Def_ECRates
-- name    : ECRates
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:47:00.530245+00:00
-- url     : https://prove2.me/theorems/85774c69-d0cb-5cc9-b909-51d00bd9d4bb
-- title:
--   Bounds for good dilation blocks and finite-width errors
-- statement:
--   At each blocklength, the product of the good multiplier channels satisfies a uniform Holevo bound. The width and error estimates control the contribution of the omitted factors and the rounding of the mask weight.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.DeterministicChannelsDilation, CapacityGap.DeterministicChannelsDilationRate, CapacityGap.CatalogueSharpDilation, EntanglementCost.BlockRates, EntanglementCost.Catalogue.Overhead. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_d7.hex_5a.Def_ECDilation
import Definitions.hex_6c.hex_bb.Def_ECMask

/- CapacityGap.DeterministicChannelsDilation -/
section
/-! Dilation-channel upper bound for heterogeneous Weyl blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset PhysicalSprinkling BlockCoordinates
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]
/-- Local good-form norm tests imply the dilation converse at any number of
blocks. Inputs in the Holevo ensemble can entangle every block. -/
theorem product_dilation_holevo [Nonempty d] (S : Fin n → System p m d)
    (hh : 0 < h) (hhp : h ≤ p) (radius : ℝ) :
    let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
    let w := fun v : Fin m → ZMod p => u ^ (univ.filter (fun i => v i ≠ 0)).card
    let B := fun j => ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
    (∀ j, (B j).IsHermitian) → (∀ j, ‖B j‖ ≤ Real.exp radius) →
      (Dilation.partner hh (productSystem S).U).holevo ≤ (n : ℝ) * radius := by
  intro u w B herm good
  apply Dilation.partner_holevo hh hhp
  intro ρ
  let f (vs : Fin n → Fin m → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq
      (ρ.matrix * Moment.blockTensor (fun j => (S j).W (vs j))).trace
  have eq : (∑ v, u ^ (univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix * (productSystem S).W v).trace) = ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n := n) (m := m) u]
    exact (blocks (p := p) n m).toEquiv.sum_comp f
  change _ ≤ _
  rw [eq]
  have bound := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (S j).W)
    herm good ρ
  simpa only [Fintype.card_fin, Real.exp_nat_mul] using bound

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.DeterministicChannelsDilationRate -/
section
/-! The dilation purity bound on the actual products of separate catalogue blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

private def splitBasis (X Y : Type) (n m : ℕ) :
    ((Fin (n*m) → X) × (Fin n → Y)) ≃ (Fin n → (Fin m → X) × Y) :=
  (((ChartPresentation.reshape X n m).prodCongr (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

private def splitEnv (X Y : Type) (n m : ℕ) :
    ((Fin (n*m) → X) × (Fin (n*m) → Y)) ≃ (Fin n → (Fin m → X) × (Fin m → Y)) :=
  (((ChartPresentation.reshape X n m).prodCongr (ChartPresentation.reshape Y n m)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

private def compactTable (hh : 0 < h) (S : Fin n → System p m d) :
    ProductTable (.ofKraus (Dilation.partner hh (productSystem S).U))
      (fun j => Dilation.partner hh (S j).U) where
  i := Equiv.refl _
  o := splitBasis _ _ n m
  k := splitEnv _ _ n m
  entries u a y := by
    classical
    obtain ⟨A,r⟩ := u
    obtain ⟨C,x⟩ := a
    let F := ChartPresentation.reshape (ZMod p)ˣ n m
    let H := ChartPresentation.reshape (Fin h) n m
    let w := ((Fintype.card ((Fin m → (ZMod p)ˣ) × (Fin m → Fin h)) : ℝ))⁻¹
    have pw : ((Fintype.card ((Fin (n*m) → (ZMod p)ˣ) × (Fin (n*m) → Fin h)) : ℝ))⁻¹ =
        ∏ _ : Fin n, w := by
      rw [← Fintype.card_congr (splitEnv (ZMod p)ˣ (Fin h) n m).symm]
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have wpos : 0 ≤ w := by dsimp [w]; positivity
    have block (j : Fin n) : BlockCoordinates.blocks n m (Dilation.word A r) j =
        Dilation.word (F A j) (H r j) := rfl
    change (Dilation.partner hh (productSystem S).U).kraus (A,r) (C,x) y =
      ∏ j, (Dilation.partner hh (S j).U).kraus ((F A) j,(H r) j) ((F C) j,x j) (y j)
    simp only [Dilation.partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus]
    erw [TensorFlags.flagged_kraus]
    simp only [
      SubsetCapacity.prob, pw, Real.sqrt_prod _ (fun _ _ => wpos), Complex.ofReal_prod]
    by_cases e : A = C
    · subst C
      simp only [if_true]
      change (∏ _ : Fin n, (Real.sqrt w : ℂ)) *
          (starRingEnd ℂ) (∏ j, ((S j).U (BlockCoordinates.blocks n m (Dilation.word A r) j) :
          Matrix d d ℂ) (x j) (y j)) = _
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [block]
      rfl
    · have hj : ∃ j, F A j ≠ F C j := by
        by_contra! he
        exact e (F.injective (funext he))
      obtain ⟨j, hj⟩ := hj
      rw [if_neg e]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- The local norm bound on each good block controls the normalized Holevo
information of the ordered dilation product at every positive blocklength. -/
theorem ordered_dilation_rate (S : Fin n → System p m d) (hh : 0 < h) (hhp : h ≤ p)
    (radius : ℝ) (r : ℕ) :
    let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
    let w := fun v : Fin m → ZMod p => u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card
    let B := fun j => ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
    (∀ j, (B j).IsHermitian) → (∀ j, ‖B j‖ ≤ Real.exp radius) →
      normalizedPowerHolevo (channelProduct
        (List.ofFn (fun j => .ofKraus (Dilation.partner hh (S j).U)))).channel r ≤
        (n : ℝ) * radius / Real.log 2 := by
  intro u w B herm good
  let T := channelProduct (List.ofFn (fun j => FiniteQuantumChannel.ofKraus
    (Dilation.partner hh (S j).U)))
  let S' (j : Fin ((r+1)*n)) := S (finProdFinEquiv.symm j).2
  let t := (Classical.choice (table_list (fun j => Dilation.partner hh (S j).U))).power r
  let c := compactTable hh S'
  have eq := (tableRelabel t c).chi_eq
  have ub := product_dilation_holevo S' hh hhp radius (fun j => herm _) (fun j => good _)
  change (blockChannel T r).chi = (Dilation.partner hh (productSystem S').U).holevoBits at eq
  change (blockChannel T r).chi / ((r+1 : ℕ) : ℝ) ≤ _
  rw [eq, KrausChannel.holevoBits_def]
  apply (div_le_iff₀ (by positivity)).2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  apply ub.trans_eq
  push_cast
  field_simp [(Real.log_pos one_lt_two).ne']

end Nonadditivity.DeterministicCatalogue
end
end

/- CapacityGap.CatalogueSharpDilation -/
section
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences DeterministicFrequency PhysicalSprinkling RegularizedHolevo
open scoped Matrix Kronecker Matrix.Norms.L2Operator

/-- Separate dilation rate in bits, on the actual products and at every blocklength. -/
theorem sharp_dilation_rate {p t n : ℕ} [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (q : QualitativeParameters.Bounds p) (ht : 0 < t) (A : Fin n → Form (ZMod p) (2*t))
    (pass : ∀ j, ‖RandomMoment.radialOperator (upper p (A j)) q.u‖ ≤ sharpNormThreshold p (2*t) q.u) (s : ℕ) :
    let b := 2*t
    let xs := List.ofFn (fun j => (⟨t,A j⟩ : WeylBlock p))
    normalizedPowerHolevo (dilationProduct xs two).channel s ≤
      ((n*b : ℕ) : ℝ) * (QIT.log2 (1 + ((p : ℝ)-1)*q.u^2)/2 + 4*QIT.log2 p/Real.sqrt b) := by
  intro b xs
  let blk (j : Fin n) := (⟨t,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b (Fin (p ^ (b / 2))) := (blk j).system two
  let D := Real.log (1 + ((p : ℝ)-1)*q.u^2)/2
  let η := 4*Real.log p/Real.sqrt b
  let r := (b : ℝ) * (D + η)
  have hb : 0 < b := by dsimp [b]; omega
  let w (v : Fin b → ZMod p) := q.u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card
  let B (j : Fin n) := ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian :=
    Moment.doubled_isHermitian w (S j).W (fun v => by simp [w]) ((blk j).weyl two).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ Real.exp r := by
    rw [← sharp_threshold_exp hb]
    simpa only [B, w, Complex.ofReal_pow] using!
      sharp_doubled_norm (upper p (A j)) ((blk j).weyl two) two (pass j)
  have ub := ordered_dilation_rate S (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (Nat.sqrt_le_self p)
    r s
  dsimp only at ub
  have hu : q.u = ((p:ℝ) - (Nat.sqrt p : ℝ)) / ((Nat.sqrt p : ℝ)*((p:ℝ)-1)) := by
    rw [q.u_eq, q.root_eq]
  rw [← hu] at ub
  have rate := ub herm bound
  have fact : dilationProduct xs two = channelProduct (List.ofFn (fun j => (blk j).dilation two)) := by
    simp [dilationProduct, xs, blk, Function.comp_def]
  rw [fact]
  apply rate.trans_eq
  change (n:ℝ)*((b:ℝ)*(D+η))/Real.log 2 =
    ((n*b:ℕ):ℝ)*(QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2+4*QIT.log2 p/Real.sqrt b)
  dsimp only [D,η,b,QIT.log2]
  push_cast
  ring

end Nonadditivity.DeterministicCatalogue
end
end

/- EntanglementCost.BlockRates -/
section
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity PhysicalSprinkling DeterministicCatalogue DeterministicFrequency
open Entropy Channels RegularizedHolevo ActualConsequences
open scoped Matrix ComplexOrder
variable {p : ℕ} [Fact p.Prime]

def overhead (p m : ℕ) := 4*Real.log p/Real.sqrt m
def ceiling (q : QualitativeParameters.Bounds p) := Real.log (1+q.k*q.u^2)/2
end EntanglementCost.Masks
end
end

/- EntanglementCost.Catalogue.Overhead -/
section
/-!
# Separate error budgets for the two catalogue rates

The selected width tends to infinity at fixed p. We take it large
enough that exceptional sites and the moment bound together cost
at most one bit per p sites in each channel.
-/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity DeterministicCatalogue
variable {p m H : ℕ} [Fact p.Prime]

theorem eventually_wide (big : 336 ≤ Real.log (p:ℝ)) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      sharpThresholdSize p ≤ 2*H ∧ 2*p ≤ 2*H ∧
      64*p*Real.log p ≤ Real.sqrt (2*halfWidth p H:ℕ) ∧
      64*p*Real.log p ≤ Real.sqrt (2*H:ℕ) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h3 : 3 ≤ p := by
    exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos hp])
  obtain ⟨N,hN⟩ := exists_nat_gt ((64*(p:ℝ)*Real.log p)^2)
  refine ⟨max (sharpThresholdSize p) (max p (max N ((period p N)^2))),?_⟩
  intro H hH
  have fit : N ≤ halfWidth p H := width_eventually h3 (by omega)
  exact ⟨by omega,by omega,Real.le_sqrt_of_sq_le (hN.le.trans (Nat.cast_le.mpr (by omega))),
    Real.le_sqrt_of_sq_le (hN.le.trans (Nat.cast_le.mpr (by omega)))⟩

theorem individual_charge {G E M b R A B : ℝ} (big : 336 ≤ Real.log (p:ℝ))
    (wide : 64*p*Real.log p ≤ Real.sqrt b) (g : 0 < G) (e : 0 ≤ E) (part : G+E=M)
    (count : E ≤ 9/Real.sqrt b * M) (z : 0 ≤ A)
    (good : A ≤ G * (R + 4*Real.log p/Real.sqrt b))
    (bad : B ≤ A + 2*E*Real.log p) :
    B ≤ M * (R + Real.log 2 / p) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0 < Real.log (p:ℝ) := by linarith
  have m : 0 < M := part ▸ add_pos_of_pos_of_nonneg g e
  have s : 0 < Real.sqrt b := lt_of_lt_of_le (by positivity) wide
  have r := nonneg_of_mul_nonneg_right (z.trans good) g
  have t := mul_le_mul_of_nonneg_right (show G ≤ M by linarith) r
  have cap : 22*Real.log p/Real.sqrt b ≤ Real.log 2 / p := by
    rw [div_le_div_iff₀ s hp]
    linarith only [wide,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) s.le,mul_pos hp lp]
  have c := mul_le_mul_of_nonneg_left cap m.le
  have f := mul_le_mul_of_nonneg_right count lp.le
  simp only [div_eq_mul_inv] at good bad t c f ⊢
  linarith only [good,bad,t,c,f]

theorem mask_charge (big : 336 ≤ Real.log (p:ℝ)) (size : 2*p ≤ m)
    (wide : 64*p*Real.log p ≤ Real.sqrt m) :
    (64*m*Real.log p/p)*Real.log 2 + 2*m*(Real.log 2/p) +
      Real.sqrt (m/4+1)*Real.log p ≤ m*(Real.log 2 * sharpShortfall p) := by
  have hp := (Fact.out : p.Prime).pos
  have mp : 0 < m := by omega
  have ml : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have lp : 0 < Real.log (p:ℝ) := by linarith
  have sq : Real.sqrt (m/4+1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith only [ml])
  have err : Real.sqrt m * Real.log p ≤ (m:ℝ)/p := by
    apply (le_div_iff₀ (by positivity)).mpr
    have k := mul_le_mul_of_nonneg_left wide (Real.sqrt_nonneg m)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at k
    linarith only [k,ml]
  have a := mul_le_mul_of_nonneg_left (wide_shortfall_scale big)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) Scalar.log_two_pos.le)
  have b := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ m*Real.log 2/(p:ℝ))
  have c := mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (by positivity : 0 ≤ (m:ℝ)/p)
  simp only [div_eq_mul_inv] at sq err a b c ⊢
  linarith only [a,b,c,err,mul_le_mul_of_nonneg_right sq lp.le,show 0 ≤ (m:ℝ)*(p:ℝ)⁻¹ by positivity]

end EntanglementCost.Catalogue
end
end


