-- Prove2me | Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
-- name    : LeanNct_Auto_Preliminaries_MKernels
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T03:48:36.929234+00:00
-- url     : https://prove2.me/theorems/f71022ff-5a42-5319-af5b-c838459d6ec6
-- title:
--   MKernels
-- statement:
--   Definitions and structural lemmas for MKernels, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_40.hex_d1.Thm_Auto_aux_coordinateSum_add
public import Theorems.hex_e1.hex_f1.Thm_Auto_aux_coordinateSum_lastCases
public import Theorems.hex_f6.hex_a0.Thm_Auto_aux_coordinateSum_smul

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
abbrev MKernel (k : ℕ) := RealVector k × RealVector k → ℝ
def lastIndex (k : ℕ) (hk : 1 ≤ k) : Fin k := ⟨k - 1, by omega⟩
def aux_predecessorIndex (k : ℕ) (hk : 1 ≤ k) : Fin (k - 1) → Fin k :=
  fun i => ⟨i.1, by omega⟩
def aux_eraseVector (k : ℕ) (hk : 1 ≤ k) (i : Fin k) (x : RealVector k) :
    RealVector (k - 1) :=
  let i' : Fin ((k - 1) + 1) := Fin.cast (by omega) i
  fun j => x (Fin.cast (by omega) (i'.succAbove j))
def aux_mToKReassociate (k : ℕ) :
    ((RealVector k × ℝ) × RealVector (k - 1)) →
      RealVector k × (RealVector (k - 1) × ℝ) :=
  fun q => (q.1.1, (q.2, q.1.2))
def aux_mToKSumShear (k : ℕ) :
    RealVector k × (RealVector (k - 1) × ℝ) →
      RealVector k × (RealVector (k - 1) × ℝ) :=
  fun q => (q.1, (q.2.1, q.2.2 - coordinateSum q.2.1))
def aux_mToKJoin (d : ℕ) : RealVector d × ℝ → RealVector (d + 1) :=
  fun q =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm (q.2, q.1)
def aux_mToKJoinProduct (d : ℕ) :
    RealVector (d + 1) × (RealVector d × ℝ) → RealVector (d + 1) × RealVector (d + 1) :=
  fun q => (q.1, aux_mToKJoin d q.2)
def aux_mToKAdd (d : ℕ) :
    RealVector (d + 1) × RealVector (d + 1) → RealVector (d + 1) × RealVector (d + 1) :=
  fun q => (q.1 + q.2, q.2)
def aux_mToKFactor (d : ℕ) :
    ((RealVector (d + 1) × ℝ) × RealVector d) →
      RealVector (d + 1) × RealVector (d + 1) :=
  fun q => aux_mToKAdd d
    (aux_mToKJoinProduct d
      (aux_mToKSumShear (d + 1) (aux_mToKReassociate (d + 1) q)))
def mToKPoint (k : ℕ) (hk : 1 ≤ k) (z : RealVector k × ℝ)
    (p : RealVector (k - 1)) : RealVector k × RealVector k :=
  (fun i =>
    if hi : i = lastIndex k hk then
      z.1 i + z.2 - coordinateSum p
    else
      let i' : Fin (k - 1) := ⟨i.1, by
        have hlast : (lastIndex k hk).1 = k - 1 := rfl
        omega⟩
      z.1 i + p i',
   fun i =>
    if hi : i = lastIndex k hk then
      z.2 - coordinateSum p
    else
      let i' : Fin (k - 1) := ⟨i.1, by
        have hlast : (lastIndex k hk).1 = k - 1 := rfl
        omega⟩
      p i')
def aux_mToKInversePoint (k : ℕ) (hk : 1 ≤ k) (y : RealVector k × RealVector k) :
    (RealVector k × ℝ) × RealVector (k - 1) :=
  let p : RealVector (k - 1) := fun i => y.2 (aux_predecessorIndex k hk i)
  ((fun i => y.1 i - y.2 i, y.2 (lastIndex k hk) + coordinateSum p), p)
theorem aux_mToKPoint_inverse (k : ℕ) (hk : 1 ≤ k) (y : RealVector k × RealVector k) :
    mToKPoint k hk (aux_mToKInversePoint k hk y).1 (aux_mToKInversePoint k hk y).2 = y := by
  apply Prod.ext
  · funext i
    by_cases hi : i = lastIndex k hk
    · subst i
      simp [mToKPoint, aux_mToKInversePoint, coordinateSum]
      ring
    · have hi_lt : i.1 < k - 1 := by
        have hlast : (lastIndex k hk).1 = k - 1 := rfl
        omega
      let i' : Fin (k - 1) := ⟨i.1, hi_lt⟩
      have hi'_eq : aux_predecessorIndex k hk i' = i := by
        apply Fin.ext
        rfl
      simp [mToKPoint, aux_mToKInversePoint, hi, i', hi'_eq]
  · funext i
    by_cases hi : i = lastIndex k hk
    · subst i
      simp [mToKPoint, aux_mToKInversePoint, coordinateSum]
    · have hi_lt : i.1 < k - 1 := by
        have hlast : (lastIndex k hk).1 = k - 1 := rfl
        omega
      let i' : Fin (k - 1) := ⟨i.1, hi_lt⟩
      have hi'_eq : aux_predecessorIndex k hk i' = i := by
        apply Fin.ext
        rfl
      simp [mToKPoint, aux_mToKInversePoint, hi, i', hi'_eq]
theorem aux_mToKInversePoint_inverse (k : ℕ) (hk : 1 ≤ k)
    (z : RealVector k × ℝ) (p : RealVector (k - 1)) :
    aux_mToKInversePoint k hk (mToKPoint k hk z p) = (z, p) := by
  have hpre (i : Fin (k - 1)) : aux_predecessorIndex k hk i ≠ lastIndex k hk := by
    intro h
    have hlast : (lastIndex k hk).1 = k - 1 := rfl
    have hpred : (aux_predecessorIndex k hk i).1 = i.1 := rfl
    rw [h] at hpred
    omega
  have hfst (i : Fin (k - 1)) :
      (mToKPoint k hk z p).1 (aux_predecessorIndex k hk i) =
        z.1 (aux_predecessorIndex k hk i) + p i := by
    have hcast :
        (⟨(aux_predecessorIndex k hk i).1, by
          have hlast : (lastIndex k hk).1 = k - 1 := rfl
          have hpred : (aux_predecessorIndex k hk i).1 = i.1 := rfl
          omega⟩ : Fin (k - 1)) = i := by
      apply Fin.ext
      rfl
    simp [mToKPoint, hpre, hcast]
  have hsnd (i : Fin (k - 1)) :
      (mToKPoint k hk z p).2 (aux_predecessorIndex k hk i) = p i := by
    have hcast :
        (⟨(aux_predecessorIndex k hk i).1, by
          have hlast : (lastIndex k hk).1 = k - 1 := rfl
          have hpred : (aux_predecessorIndex k hk i).1 = i.1 := rfl
          omega⟩ : Fin (k - 1)) = i := by
      apply Fin.ext
      rfl
    simp [mToKPoint, hpre, hcast]
  have hlastfst :
      (mToKPoint k hk z p).1 (lastIndex k hk) =
        z.1 (lastIndex k hk) + z.2 - coordinateSum p := by
    simp [mToKPoint]
  have hlastsnd :
      (mToKPoint k hk z p).2 (lastIndex k hk) = z.2 - coordinateSum p := by
    simp [mToKPoint]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change (mToKPoint k hk z p).1 i - (mToKPoint k hk z p).2 i = z.1 i
      by_cases hi : i = lastIndex k hk
      · subst i
        rw [hlastfst, hlastsnd]
        ring
      · have hi_lt : i.1 < k - 1 := by
          have hlast_index : (lastIndex k hk).1 = k - 1 := rfl
          omega
        let i' : Fin (k - 1) := ⟨i.1, hi_lt⟩
        have hi'_eq : aux_predecessorIndex k hk i' = i := by
          apply Fin.ext
          rfl
        rw [← hi'_eq, hfst, hsnd]
        ring
    · change (mToKPoint k hk z p).2 (lastIndex k hk) +
          coordinateSum (fun i : Fin (k - 1) =>
            (mToKPoint k hk z p).2 (aux_predecessorIndex k hk i)) = z.2
      rw [hlastsnd]
      have hp : (fun i : Fin (k - 1) =>
          (mToKPoint k hk z p).2 (aux_predecessorIndex k hk i)) = p := by
        funext i
        exact hsnd i
      rw [hp]
      ring
  · funext i
    change (mToKPoint k hk z p).2 (aux_predecessorIndex k hk i) = p i
    exact hsnd i
def aux_mToKLinearEquiv (k : ℕ) (hk : 1 ≤ k) :
    ((RealVector k × ℝ) × RealVector (k - 1)) ≃ₗ[ℝ] (RealVector k × RealVector k) where
  toFun q := mToKPoint k hk q.1 q.2
  invFun := aux_mToKInversePoint k hk
  left_inv q := aux_mToKInversePoint_inverse k hk q.1 q.2
  right_inv := aux_mToKPoint_inverse k hk
  map_add' q r := by
    apply Prod.ext <;> funext i
    all_goals
      by_cases hi : i = lastIndex k hk <;>
        simp [mToKPoint, hi, aux_coordinateSum_add] <;> ring
  map_smul' c q := by
    apply Prod.ext <;> funext i
    all_goals
      by_cases hi : i = lastIndex k hk <;>
        simp [mToKPoint, hi, aux_coordinateSum_smul] <;> ring
noncomputable def aux_mToKContinuousLinearEquiv (k : ℕ) (hk : 1 ≤ k) :
    ((RealVector k × ℝ) × RealVector (k - 1)) ≃L[ℝ] (RealVector k × RealVector k) :=
  (aux_mToKLinearEquiv k hk).toContinuousLinearEquiv
def mToK (k : ℕ) (hk : 1 ≤ k) (M : MKernel k) : KKernel k :=
  fun z => ∫ p : RealVector (k - 1), M (mToKPoint k hk z p)
def tensorSquare (phi : ℝ → ℝ) : ℝ × ℝ → ℝ := fun y => phi y.1 * phi y.2
def aux_diagonalShift {k : ℕ} (y : RealVector k × RealVector k) (i : Fin k) (q : ℝ) :
    RealVector k × RealVector k :=
  (Function.update y.1 i (y.1 i - q), Function.update y.2 i (y.2 i - q))
def diagonalConvolution {k : ℕ} (rho : MKernel k) (i : Fin k) (phi : ℝ → ℝ) :
    MKernel k :=
  fun y => ∫ q : ℝ, rho (aux_diagonalShift y i q) * phi q
def realConvolution (phi psi : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ q : ℝ, phi (x - q) * psi q
noncomputable def aux_convolutionAlongShear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (alpha : E) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1 - p.2 • alpha, p.2)
  invFun p := (p.1 + p.2 • alpha, p.2)
  left_inv p := by
    rcases p with ⟨x, q⟩
    apply Prod.ext
    · exact sub_add_cancel x (q • alpha)
    · rfl
  right_inv p := by
    rcases p with ⟨x, q⟩
    apply Prod.ext
    · exact add_sub_cancel_right x (q • alpha)
    · rfl
  map_add' p q := by
    rcases p with ⟨x, r⟩
    rcases q with ⟨y, s⟩
    apply Prod.ext
    · change x + y - (r + s) • alpha = (x - r • alpha) + (y - s • alpha)
      rw [add_smul]
      abel
    · rfl
  map_smul' c p := by
    rcases p with ⟨x, q⟩
    apply Prod.ext
    · change c • x - (c * q) • alpha = c • (x - q • alpha)
      rw [smul_sub, smul_smul]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def diagonalDirection (k : ℕ) (i : Fin k) : RealVector k × RealVector k :=
  (Pi.single i 1, Pi.single i 1)
def cauchySchwarzLift {k J : ℕ} (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) : MKernel (k + 1) :=
  fun y => ∑ j,
    |rho j (fun i => y.1 i.castSucc, fun i => y.2 i.castSucc)| *
      tensorSquare (phi j) (y.1 (Fin.last k), y.2 (Fin.last k))
noncomputable def aux_cauchySchwarzLiftReassociate (k : ℕ) :
    ((RealVector k × ℝ) × (RealVector k × ℝ)) ≃L[ℝ]
      ((RealVector k × RealVector k) × (ℝ × ℝ)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv p := by
    rcases p with ⟨⟨a, r⟩, ⟨b, s⟩⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨r, s⟩⟩
    rfl
  map_add' p q := by
    rcases p with ⟨⟨a, r⟩, ⟨b, s⟩⟩
    rcases q with ⟨⟨a', r'⟩, ⟨b', s'⟩⟩
    rfl
  map_smul' c p := by
    rcases p with ⟨⟨a, r⟩, ⟨b, s⟩⟩
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def aux_cauchySchwarzLiftEquiv (k : ℕ) :
    (RealVector (k + 1) × RealVector (k + 1)) ≃L[ℝ]
      ((RealVector k × RealVector k) × (ℝ × ℝ)) :=
  ((aux_lastCoordinateSplit k).prodCongr (aux_lastCoordinateSplit k)).trans
    (aux_cauchySchwarzLiftReassociate k)
noncomputable def aux_tensorSquareExtensionEquiv (d : ℕ) (i : Fin (d + 1)) :
    (RealVector (d + 1) × RealVector (d + 1)) ≃L[ℝ]
      ((RealVector d × RealVector d) × (ℝ × ℝ)) :=
  ((aux_eraseCoordinateSplit d i).prodCongr (aux_eraseCoordinateSplit d i)).trans
    (aux_cauchySchwarzLiftReassociate d)
def cauchySchwarzKernel {k J : ℕ} (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (i : Fin k) : MKernel k :=
  fun y => ∑ j, diagonalConvolution (rho j) i (phi j) y
def doublyCauchySchwarzKernel {k J : ℕ} (rho : Fin J → MKernel k)
    (phi : Fin J → ℝ → ℝ) (i : Fin k) : MKernel k :=
  fun y => ∑ j, diagonalConvolution (rho j) i (realConvolution (phi j) (phi j)) y
def tensorSquareExtension (k : ℕ) (hk : 1 ≤ k) (i : Fin k) (tildeM : MKernel (k - 1))
    (phi : ℝ → ℝ) : MKernel k :=
  fun y => tildeM (aux_eraseVector k hk i y.1, aux_eraseVector k hk i y.2) *
    tensorSquare phi (y.1 i, y.2 i)
def prismForm (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (M : MKernel k)
    (F : Fin n → RealVector n → ℝ) : ℝ :=
  prismBrascampLiebForm n k hk hkn (mToK k hk M) F
def aux_nonlastIndex (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : Fin n :=
  ⟨i.1, by
    by_contra h
    have hge : n ≤ i.1 := Nat.le_of_not_gt h
    have hle : i.1 ≤ n := Nat.le_of_lt_succ i.2
    have : i = Fin.last n := by
      apply Fin.ext
      simp only [Fin.last]
      omega
    exact hi this⟩
noncomputable def aux_lastFibreEquiv (d : ℕ) (s : ℝ) :
    RealVector (d + 1) ≃ᵐ (ℝ × RealVector d) where
  toFun p := (s - coordinateSum p, fun j => p j.castSucc)
  invFun qr := Fin.lastCases (s - coordinateSum qr.2 - qr.1) (fun j => qr.2 j)
  left_inv p := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      unfold coordinateSum
      rw [Fin.sum_univ_castSucc]
      ring
    · simp
  right_inv qr := by
    apply Prod.ext
    · change s - coordinateSum
        (Fin.lastCases (s - coordinateSum qr.2 - qr.1) (fun j => qr.2 j)) = qr.1
      rw [aux_coordinateSum_lastCases]
      ring
    · funext j
      simp
  measurable_toFun := by
    apply Measurable.prodMk
    · exact (continuous_const.sub (aux_continuous_coordinateSum (d + 1))).measurable
    · exact (continuous_pi fun j => continuous_apply j.castSucc).measurable
  measurable_invFun := by
    dsimp
    apply Continuous.measurable
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      convert (continuous_const.sub ((aux_continuous_coordinateSum d).comp continuous_snd)).sub
        continuous_fst using 1 <;> rfl
    · simpa [Fin.lastCases, Function.comp_def] using (continuous_apply j).comp continuous_snd
noncomputable def aux_baseReorderOne (n : ℕ) :
    ((RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) ≃ᵐ
      (RealVector (n - 1 + 1) × (ℝ × ℝ)) :=
  (MeasurableEquiv.prodComm :
    ((RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) ≃ᵐ
      (RealVector (n - 1 + 1) × (RealVector 1 × RealVector 1))).trans
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector (n - 1 + 1)))
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))
      (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))))
def aux_rankOneFactor (n : ℕ) (hn : 1 ≤ n) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (x : RealVector (n - 1 + 1)) (r : ℝ) : ℝ :=
  phi (r + coordinateSum x) *
    ∏ i : Fin (n - 1 + 1),
      F (prismIndex (n := n) (k := 1) (by omega) hn i)
        (concatVector n 1 hn (fun _ : Fin 1 => r) (eraseVector i x))
def aux_rankOneRawIntegrand (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) : ℝ :=
  c * aux_rankOneFactor n hn phi F p.2 (p.1.1 0) *
    aux_rankOneFactor n hn phi F p.2 (p.1.2 0)
def aux_fibreTranslate (d : ℕ) (j : Fin d) (q : ℝ) (p : RealVector d) :
    RealVector d :=
  p + q • Pi.single j 1
abbrev aux_mToKDiagonalZSpace (k : ℕ) := RealVector k × ℝ
abbrev aux_mToKDiagonalPSpace (k : ℕ) := RealVector (k - 1)
abbrev aux_mToKDiagonalQSpace (k : ℕ) :=
  aux_mToKDiagonalZSpace k × (aux_mToKDiagonalPSpace k × ℝ)
noncomputable def aux_mToKDiagonalRawAssoc (k : ℕ) :
    aux_mToKDiagonalQSpace k ≃L[ℝ]
      ((aux_mToKDiagonalZSpace k × aux_mToKDiagonalPSpace k) × ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (RealVector k × ℝ) (RealVector (k - 1)) ℝ).symm
noncomputable def aux_mToKDiagonalRawEquiv (k : ℕ) (hk : 1 ≤ k) (i : Fin k) :
    aux_mToKDiagonalQSpace k ≃L[ℝ]
      ((RealVector k × RealVector k) × ℝ) :=
  ((aux_mToKDiagonalRawAssoc k).trans
    ((aux_mToKContinuousLinearEquiv k hk).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans
    (aux_convolutionAlongShear (diagonalDirection k i))
end
end Auto


