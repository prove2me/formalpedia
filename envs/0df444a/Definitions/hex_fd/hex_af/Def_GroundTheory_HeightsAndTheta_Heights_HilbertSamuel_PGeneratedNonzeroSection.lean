-- Prove2me | Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:53:46.825543+00:00
-- url     : https://prove2.me/theorems/fdaf0fa2-2037-50a8-935d-dbedb73b6b95
-- title:
--   PGenerated Nonzero Section
-- statement:
--   Definitions and structural lemmas for PGenerated Nonzero Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_16.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
section Faces
variable {S : Type} [CommRing S]
def chartCell (c : ∀ k, ι k) : KH.Cell K ι 0 :=
  ⟨fun k => {c k}, fun k => Finset.singleton_nonempty _, by simp⟩
theorem pairCell_prop (c : ∀ k, ι k) (k₀ : K) (b : ι k₀) (hb : b ≠ c k₀) :
    (∀ k, (Function.update (fun k => ({c k} : Finset (ι k))) k₀ {c k₀, b} k).Nonempty) ∧
      ∑ k, ((Function.update (fun k => ({c k} : Finset (ι k))) k₀ {c k₀, b} k).card - 1) = 1 := by
  classical
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k = k₀
    · subst hk; rw [Function.update_self]; exact Finset.insert_nonempty _ _
    · rw [Function.update_of_ne hk]; exact Finset.singleton_nonempty _
  · rw [Finset.sum_eq_single k₀]
    · rw [Function.update_self, Finset.card_pair hb.symm]
    · intro k _ hk
      rw [Function.update_of_ne hk, Finset.card_singleton]; rfl
    · intro h; exact absurd (Finset.mem_univ k₀) h
def pairCell (c : ∀ k, ι k) (k₀ : K) (b : ι k₀) (hb : b ≠ c k₀) : KH.Cell K ι 1 :=
  ⟨Function.update (fun k => ({c k} : Finset (ι k))) k₀ {c k₀, b}, pairCell_prop c k₀ b hb⟩
end Faces
section Eval
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
theorem aeval_eq_zero_of_mem {f : MRing ι} (hf : f ∈ mCoordIdeal y) : aeval y f = 0 := by
  have h : (MvPolynomial.eval (fun _ : K => (1 : Ω))).comp
      (mConeMap y : MRing ι →ₐ[ℤ] MvPolynomial K Ω).toRingHom = (aeval y : MRing ι →ₐ[ℤ] Ω).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro p; simp [mConeMap]
  have h2 := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [← h2, show mConeMap y f = 0 from (RingHom.mem_ker).mp hf, map_zero]
theorem aeval_map_int (f : MRing ι) : aeval y (MvPolynomial.map (Int.castRingHom ℚ) f) = aeval y f :=
  MvPolynomial.aeval_map_algebraMap ℚ y f
theorem aeval_eq_zero_of_mem_genIdeal (f : MRingOver ℚ ι) (hf : f ∈ KH.genIdeal y) : aeval y f = 0 := by
  have hle : KH.genIdeal y ≤ RingHom.ker (aeval y : MRingOver ℚ ι →ₐ[ℚ] Ω) := by
    unfold KH.genIdeal
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker, aeval_map_int]
    exact aeval_eq_zero_of_mem y hg
  exact (RingHom.mem_ker).mp (hle hf)
def evQ : (MRingOver ℚ ι ⧸ KH.genIdeal y) →ₐ[ℚ] Ω :=
  Ideal.Quotient.liftₐ (KH.genIdeal y) (aeval y) (aeval_eq_zero_of_mem_genIdeal y)
theorem evQ_mk (p : MRingOver ℚ ι) : evQ y (Ideal.Quotient.mk (KH.genIdeal y) p) = aeval y p := rfl
theorem evQ_smul (r : MRingOver ℚ ι) (m : MRingOver ℚ ι ⧸ KH.genIdeal y) :
    evQ y (r • m) = aeval y r * evQ y m := by
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
  show evQ y (Ideal.Quotient.mk _ (r * m)) = _
  rw [evQ_mk, evQ_mk, map_mul]
def NonzeroOn (I : ∀ k, Finset (ι k)) : Prop :=
  ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0
variable {y}
theorem aeval_ne_zero_of_mem {I : ∀ k, Finset (ι k)} (hI : NonzeroOn y I) {t : MRingOver ℚ ι}
    (ht : t ∈ KH.cellMon ℚ I) : aeval y t ≠ 0 := by
  unfold KH.cellMon at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨k, i, hi, rfl⟩ := hx
    rw [aeval_X]
    exact hI k i hi
  | one => simp
  | mul x z _ _ hx hz => rw [map_mul]; exact mul_ne_zero hx hz
variable (y)
def ev (I : ∀ k, Finset (ι k)) (hI : NonzeroOn y I)
    (x : LocalizedModule (KH.cellMon ℚ I) (MRingOver ℚ ι ⧸ KH.genIdeal y)) : Ω :=
  LocalizedModule.liftOn x (fun p => evQ y p.1 / aeval y (p.2 : MRingOver ℚ ι)) (by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨u, hu⟩
    simp only [Submonoid.smul_def] at hu
    have h := congrArg (evQ y) hu
    rw [evQ_smul, evQ_smul, evQ_smul, evQ_smul] at h
    have hu0 := aeval_ne_zero_of_mem hI u.2
    have hs0 := aeval_ne_zero_of_mem hI s.2
    have ht0 := aeval_ne_zero_of_mem hI t.2
    dsimp only
    rw [div_eq_div_iff hs0 ht0]
    have h' := mul_left_cancel₀ hu0 h
    linear_combination h')
theorem ev_mk (I : ∀ k, Finset (ι k)) (hI : NonzeroOn y I) (m : MRingOver ℚ ι ⧸ KH.genIdeal y)
    (s : KH.cellMon ℚ I) : ev y I hI (LocalizedModule.mk m s) = evQ y m / aeval y (s : MRingOver ℚ ι) :=
  LocalizedModule.liftOn_mk _ _ _
def evHom (I : ∀ k, Finset (ι k)) (hI : NonzeroOn y I) :
    LocalizedModule (KH.cellMon ℚ I) (MRingOver ℚ ι ⧸ KH.genIdeal y) →+* Ω where
  toFun := ev y I hI
  map_one' := by
    rw [show (1 : LocalizedModule (KH.cellMon ℚ I) (MRingOver ℚ ι ⧸ KH.genIdeal y)) = LocalizedModule.mk 1 1 by
      rw [OreLocalization.one_def], ev_mk]
    simp
  map_mul' x x' := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      induction x' using LocalizedModule.induction_on with
      | h m' s' =>
        rw [LocalizedModule.mk_mul_mk, ev_mk, ev_mk, ev_mk, map_mul, Submonoid.coe_mul, map_mul]
        exact div_mul_div_comm _ _ _ _ |>.symm
  map_zero' := by
    rw [← LocalizedModule.zero_mk 1, ev_mk, map_zero, zero_div]
  map_add' x x' := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      induction x' using LocalizedModule.induction_on with
      | h m' s' =>
        have hs0 := aeval_ne_zero_of_mem hI s.2
        have hs0' := aeval_ne_zero_of_mem hI s'.2
        rw [LocalizedModule.mk_add_mk, ev_mk, ev_mk, ev_mk]
        simp only [Submonoid.smul_def, map_add, evQ_smul, Submonoid.coe_mul, map_mul]
        field_simp
theorem evHom_mk (I : ∀ k, Finset (ι k)) (hI : NonzeroOn y I) (m : MRingOver ℚ ι ⧸ KH.genIdeal y)
    (s : KH.cellMon ℚ I) :
    evHom y I hI (LocalizedModule.mk m s) = evQ y m / aeval y (s : MRingOver ℚ ι) :=
  ev_mk y I hI m s
theorem evHom_smul (I : ∀ k, Finset (ι k)) (hI : NonzeroOn y I) (q : ℚ)
    (x : LocalizedModule (KH.cellMon ℚ I) (MRingOver ℚ ι ⧸ KH.genIdeal y)) :
    evHom y I hI (q • x) = q • evHom y I hI x := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.smul'_mk, evHom_mk, evHom_mk, map_smul, smul_div_assoc]
def evLin (I : ∀ k, Finset (ι k)) (hI : NonzeroOn y I) :
    LocalizedModule (KH.cellMon ℚ I) (MRingOver ℚ ι ⧸ KH.genIdeal y) →ₗ[ℚ] Ω where
  toFun := evHom y I hI
  map_add' := map_add _
  map_smul' := evHom_smul y I hI
end Eval
section Glue
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
theorem nonzeroOn_chart {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : NonzeroOn y (chartCell c).1 :=
  fun k i hi => by rw [Finset.mem_singleton.mp hi]; exact hc k
open Classical in

def val (z : KH.CechC ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0) (c : ∀ k, ι k) : Ω :=
  if h : ∀ k, y ⟨k, c k⟩ ≠ 0 then evHom y _ (nonzeroOn_chart y h) (z (chartCell c)) else 0
end Glue
section Integral
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
def ratChart (c : ∀ k, ι k) : Submodule ℚ Ω where
  carrier := {w | ∃ D : ℕ, 0 < D ∧ (D : Ω) * w ∈ chartRingZ y c}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨D₁, h₁, ha⟩ ⟨D₂, h₂, hb⟩
    refine ⟨D₁ * D₂, Nat.mul_pos h₁ h₂, ?_⟩
    have e : ((D₁ * D₂ : ℕ) : Ω) * (a + b) = (D₂ : Ω) * ((D₁ : Ω) * a) + (D₁ : Ω) * ((D₂ : Ω) * b) := by
      push_cast; ring
    rw [e]
    exact add_mem (mul_mem (natCast_mem _ _) ha) (mul_mem (natCast_mem _ _) hb)
  smul_mem' := by
    rintro q w ⟨D, hD, hw⟩
    refine ⟨q.den * D, Nat.mul_pos q.den_pos hD, ?_⟩
    have hq : (q : Ω) * (q.den : Ω) = (q.num : Ω) := by
      have := congrArg (fun r : ℚ => (r : Ω)) (Rat.mul_den_eq_num q)
      push_cast at this
      exact this
    have e : ((q.den * D : ℕ) : Ω) * (q • w) = (q.num : Ω) * ((D : Ω) * w) := by
      rw [Rat.smul_def]
      push_cast
      linear_combination ((D : Ω) * w) * hq
    rw [e]
    exact mul_mem (intCast_mem _ _) hw
end Integral
end GeneratedNonzeroSection
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


