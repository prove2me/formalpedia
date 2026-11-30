-- Prove2me | Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:34:13.557593+00:00
-- url     : https://prove2.me/theorems/79ca5230-5174-4b21-803b-873393e3eb6d
-- title:
--   Local Data Real Place
-- statement:
--   Definitions and structural lemmas for Local Data Real Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalDataRealPlace.lean

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.S
open Formalism.BasicNotions MeasureTheory
open scoped InnerProductSpace ComplexOrder nonZeroDivisors NumberField
section S1bNum
variable (D : D7)
def plEmb (v : D.what₂.Tau) : D.host.E →+* ℂ := D.host.emb (D.eTau v).1
def rhoReal (i s : ℕ) : ℝ := D.host.rdE ^ (-((((2 * D.R.rS + 3 : ℕ) : ℤ) - 2 * (i : ℤ) - (s : ℤ))))
def locBlocksFrom (ρ : ℕ → ℕ → ℝ) (v : D.what₂.Tau) : ℕ → List (D.host.E × ℕ) → List (ℂ × ℕ)
  | _, [] => []
  | a, (t, s) :: bs => (((ρ (a + 1) s : ℝ) : ℂ) * plEmb D v t, s) :: locBlocksFrom ρ v (a + s) bs
def locBlocks (ρ : ℕ → ℕ → ℝ) (v : D.what₂.Tau) (bs : List (D.host.E × ℕ)) : List (ℂ × ℕ) :=
  locBlocksFrom D ρ v 0 bs
theorem locBlocksFrom_snd (ρ : ℕ → ℕ → ℝ) (v : D.what₂.Tau) (bs : List (D.host.E × ℕ)) :
    ∀ a, (locBlocksFrom D ρ v a bs).map Prod.snd = bs.map Prod.snd := by
  induction bs with
  | nil => intro a; rfl
  | cons b bs ih => intro a; obtain ⟨t, s⟩ := b; simp [locBlocksFrom, ih]
theorem locBlocksFrom_ok (ρ : ℕ → ℕ → ℝ) (hρ : ∀ i s, ρ i s ≠ 0) (v : D.what₂.Tau) (bs : List (D.host.E × ℕ)) :
    ∀ a, (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) → ∀ p ∈ locBlocksFrom D ρ v a bs, p.1 ≠ 0 ∧ 1 ≤ p.2 := by
  induction bs with
  | nil => intro a _ p hp; simp [locBlocksFrom] at hp
  | cons b bs ih =>
    intro a h p hp
    obtain ⟨t, s⟩ := b
    simp only [locBlocksFrom, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have hb := h (t, s) (by simp)
      exact ⟨mul_ne_zero (by exact_mod_cast hρ (a + 1) s) ((map_ne_zero (plEmb D v)).2 hb.1), hb.2⟩
    · exact ih (a + s) (fun b hb => h b (by simp [hb])) p hp
def ptLocS (ρ : ℕ → ℕ → ℝ) (hρ : ∀ i s, ρ i s ≠ 0) (v : D.what₂.Tau) {i : ℕ} (γ : Point D.host.E i) : Point ℂ i :=
  ⟨locBlocks D ρ v γ.1, locBlocksFrom_ok D ρ hρ v γ.1 0 γ.2.1, by
    rw [locBlocks, locBlocksFrom_snd]; exact γ.2.2⟩
def ptWeightG (ρ : ℕ → ℕ → ℝ) (T T' : ℝ) (bs : List (D.host.E × ℕ)) : ℝ :=
  ∏ v, ptWeightFrom D.R.k D.R.rS T T' 0 (locBlocks D ρ v bs)
def ptSnoc {j : ℕ} (h : Point D.host.E j) (t : D.host.E) (ht : t ≠ 0) (s : ℕ) (hs : 1 ≤ s) :
    Point D.host.E (j + s) :=
  ⟨h.1 ++ [(t, s)], by
    refine ⟨fun b hb => ?_, ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact h.2.1 b hb
      · rw [List.mem_singleton.1 hb]; exact ⟨ht, hs⟩
    · simp [h.2.2]⟩
def embInf : D.host.E →+ (D.what₂.Tau → ℂ) := (RingHom.pi fun v => plEmb D v).toAddMonoidHom
def cPsi (δ : D.host.E) (v : D.what₂.Tau) : ℂ := 4 * (Real.pi : ℂ) / plEmb D v δ
def kaV (δ : D.host.E) (v : D.what₂.Tau) : ℝ := 2 * Real.pi / ‖plEmb D v δ‖
def dualPsi (δ : D.host.E) (L : Submodule ℤ D.host.E) : Set D.host.E :=
  {l | ∀ c ∈ L, ∃ z : ℤ, Algebra.trace ℚ D.host.E (l * c / δ) = (z : ℚ)}
def FullLat (L : Submodule ℤ D.host.E) : Prop :=
  L.FG ∧ Submodule.span ℚ (L : Set D.host.E) = ⊤
def embInfS (c : ℝ) : D.host.E →+ (D.what₂.Tau → ℂ) :=
  { toFun := fun x v => ((c : ℝ) : ℂ) * plEmb D v x
    map_zero' := by funext v; simp
    map_add' := fun x y => by funext v; simp [mul_add] }
def IsCovol (κ c : ℝ) (L : Submodule ℤ D.host.E) : Prop :=
  ∃ F : Set (D.what₂.Tau → ℂ), MeasurableSet F ∧
    IsAddFundamentalDomain (L.toAddSubgroup.map (embInfS D c)) F volume ∧ volume F = ENNReal.ofReal κ
end S1bNum
section Kernels
def PSDK {α : Type*} (K : α → α → ℂ) : Prop :=
  ∀ (X : Finset α) (a : α → ℂ), 0 ≤ ∑ p ∈ X, ∑ q ∈ X, star (a p) * K p q * a q
def KLE {α : Type*} (K L : α → α → ℂ) : Prop := PSDK (fun p q => L p q - K p q)
end Kernels
section S1bData
variable (D : D7)
structure LocalDataRealPlace where
  lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ
  u : Fin D.R.k → ℝ
  u' : Fin D.R.k → ℝ
  l : Fin D.R.k
  a : ℝ
  b : ℝ
  a1 : ℝ
  b1 : ℝ
structure LatticeDataWithDual where
  La : ℕ → ℕ → Submodule ℤ D.host.E
  La' : ℕ → ℕ → Submodule ℤ D.host.E
  aaV : ℕ → ℕ → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E
  aaP : ℕ → ℕ → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E
  κ : ℝ
  ρ : ℕ → ℕ → ℝ
structure KernelData where
  K : (i : ℕ) → Point D.host.E i → Point D.host.E i → ℂ
  Th : (j s : ℕ) → D.host.E → Point D.host.E j → Point D.host.E j → ℂ
  e : ℕ → ℝ
def IsBlockSL2Embedding (i s : ℕ) : Prop := 1 ≤ i ∧ 1 ≤ s ∧ i - 1 + s ≤ D.R.rS + 1
def LatAx (δ : D.host.E) (L : LatticeDataWithDual D) : Prop :=
  0 < L.κ ∧ ∀ i s, IsBlockSL2Embedding D i s →
    0 < L.ρ i s ∧ FullLat D (L.La i s) ∧ FullLat D (L.La' i s) ∧ IsCovol D L.κ (L.ρ i s) (L.La i s) ∧
    dualPsi D δ (L.La i s) ⊆ (L.aaV i s : Set D.host.E) ∧ (L.La' i s : Set D.host.E) ⊆ (L.aaP i s : Set D.host.E)
def IsFrameScale (L : LatticeDataWithDual D) (ϱ : ℝ) : Prop :=
  0 < ϱ ∧ ∀ i s, IsBlockSL2Embedding D i s → L.ρ i s = ϱ ^ (-((((2 * D.R.rS + 3 : ℕ) : ℤ) - 2 * (i : ℤ) - (s : ℤ))))
def ArithAx (L : LatticeDataWithDual D) (Kd : KernelData D) : Prop :=
  (∀ p q, Kd.K 0 p q = 1) ∧
  (∀ i, i ≤ D.R.rS + 1 → PSDK (Kd.K i)) ∧
  (∀ i, 1 ≤ i → i ≤ D.R.rS + 1 → 0 ≤ Kd.e i ∧ Kd.e i ≤ 1) ∧

  (∀ (j s : ℕ) (hs : 1 ≤ s), j + s ≤ D.R.rS + 1 → ∀ (h h' : Point D.host.E j) (t t' : D.host.E)
      (ht : t ≠ 0) (ht' : t' ≠ 0),
      Kd.K (j + s) (ptSnoc D h t ht s hs) (ptSnoc D h' t' ht' s hs) ≠ 0 →
        (if j + s = D.R.rS + 1 ∧ s = 1 then t = t' else t⁻¹ - t'⁻¹ ∈ L.La' (j + 1) s)) ∧

  (∀ (j s : ℕ) (hs : 1 ≤ s), j + s ≤ D.R.rS + 1 →
    (∀ (t : D.host.E) (ht : t ≠ 0),
      KLE (fun h h' : Point D.host.E j => Kd.K (j + s) (ptSnoc D h t ht s hs) (ptSnoc D h' t ht s hs))
        (Kd.Th j s t)) ∧
    (∀ t, ∀ l ∈ L.La (j + 1) s, Kd.Th j s (t + l) = Kd.Th j s t) ∧
    (∀ t, PSDK (Kd.Th j s t)) ∧
    (∀ X : Finset D.host.E, (∀ t ∈ X, ∀ t' ∈ X, t - t' ∈ L.La (j + 1) s → t = t') →
      KLE (fun h h' => ∑ t ∈ X, Kd.Th j s t h h') (fun h h' => (1 + (Kd.e (j + s) : ℂ)) * Kd.K j h h')))
end S1bData
section Sizes
variable (D : D7)
def supBe (ka T T' : ℝ) (x : LocalDataRealPlace D) (J : Set ℝ) : ℝ :=
  sSup ((beS ka D.R.rS x.lam T T' x.u x.u') '' J)
def xSz (C1 C2 N ka T T' : ℝ) (x : LocalDataRealPlace D) (i : ℕ) : ℝ :=
  C1 * supBe D ka T T' x (if i = 1 then Set.Icc x.a1 x.b1 else Set.Icc x.a x.b) *
    (C2 * ka * N / (x.b - x.a)) ^ (2 * i - 2)
def LamSz (C1 C2 N ka T T' : ℝ) (x : LocalDataRealPlace D) (i s : ℕ) : ℝ :=
  C1 * supBe D ka T T' x (Set.Icc x.a x.b) * (C2 * ka * N / (x.b - x.a)) ^ (2 * (i - 1) + s - 1)
def LamPSz (C1 C2 N ka T T' : ℝ) (x : LocalDataRealPlace D) (i : ℕ) : ℝ :=
  Real.sqrt (C1 * supBe D ka T T' x (Set.Icc x.a x.b) * ka ^ (2 * i - 1) * (T * T') ^ (-(1 / 2 : ℝ)) *
    (C2 * N / (x.b - x.a)) ^ (2 * (i - 1)))
def nrmHalf (aa : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : ℝ :=
  Real.sqrt ((FractionalIdeal.absNorm aa : ℚ) : ℝ)
def ThInvF (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) : ℝ :=
  sSup ({y | ∃ i, 1 ≤ i ∧ i ≤ D.R.rS + 1 ∧
          y = (∏ v, xSz D C1 C2 N (kaV D δ v) T T' (x v) i) / nrmHalf D (L.aaV i 1)} ∪
        {y | ∃ i s, 1 ≤ i ∧ 2 ≤ s ∧ i - 1 + s ≤ D.R.rS + 1 ∧
          y = (∏ v, LamSz D C1 C2 N (kaV D δ v) T T' (x v) i s) /
            min (nrmHalf D (L.aaV i s)) (nrmHalf D (L.aaP i (s - 1)))} ∪
        {y | ∃ i, 1 ≤ i ∧ i ≤ D.R.rS ∧
          y = (∏ v, LamPSz D C1 C2 N (kaV D δ v) T T' (x v) i) / nrmHalf D (L.aaP i (D.R.rS + 2 - i))})
def ThS (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) : ℝ :=
  ThInvF D C1 C2 N T T' δ x L ^ (-(1 / (D.R.f : ℝ)))
def minFac (x y : ℝ) (K : ℕ) : ℝ := if y = 0 then 1 else min 1 ((x / y) ^ K)
end Sizes
section Rows
def SRowForm {ι P Tau : Type*} [Fintype Tau] (HSv : Tau → Type*) (ip : ∀ v, HSv v → HSv v → ℂ)
    (n : P → ℝ) (c : ι → P → ℂ) (V : ∀ v, P → HSv v) : ENNReal :=
  ∑' ρ, ENNReal.ofReal (∑' q : P × P,
    (c ρ q.1 * star (c ρ q.2) * ((Real.sqrt (n q.1) * Real.sqrt (n q.2) : ℝ) : ℂ) *
      ∏ v, ip v (V v q.1) (V v q.2))).re
def RowsAx {ι P Tau : Type*} [Fintype Tau] (HSv : Tau → Type*) (ip : ∀ v, HSv v → HSv v → ℂ)
    (K : P → P → ℂ) (n : P → ℝ) (c : ι → P → ℂ) (V : ∀ v, P → HSv v) : Prop :=
  (∀ R : Finset ι, KLE (fun h h' => ∑ ρ ∈ R, c ρ h * star (c ρ h')) K) ∧
  ∀ ρ, Summable (fun h => ‖c ρ h‖ * Real.sqrt (n h) * ∏ v, Real.sqrt (ip v (V v h) (V v h)).re)
def jNorm2One {Tau : Type*} [Fintype Tau] (HSv : Tau → Type*) (nsq : ∀ v, HSv v → ℝ)
    (k r : ℕ) (T T' κ : ℝ) (jv : ∀ v, (Fin r → ℂ) × ℂ → HSv v) : ENNReal :=
  (∏ v, ∫⁻ p : (Fin r → ℂ) × ℂ, ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' p * nsq v (jv v p))) /
    ENNReal.ofReal κ ^ (r + 1)
end Rows
end Formalism.MainNotions.S


