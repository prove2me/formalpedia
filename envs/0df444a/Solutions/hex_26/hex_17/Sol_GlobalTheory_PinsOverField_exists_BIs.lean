-- Prove2me | solution 1 for GlobalTheory.PinsOverField.exists_BIs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:22:23.254228+00:00
-- url     : https://prove2.me/submissions/d74bd4d0-c36a-4aea-b92a-64d61776053c

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValues
import Definitions.hex_7d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PbEqOfTie
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_42.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoversAtOverField
import Definitions.hex_9a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormalisedTupleDataOverCoefficientField
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Mem_BVal_mem_of_primes
import Theorems.hex_2a.hex_71.Thm_GlobalTheory_Mem_BVal_onId_prime
import Theorems.hex_7d.hex_da.Thm_GlobalTheory_TwistValues_xiH_locK_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PinsOverField
open GlobalTheory.CoverHalf GlobalTheory.TwistField GlobalTheory.PinnedData
open scoped nonZeroDivisors
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (i : Fin D.R.m)
theorem locK_mem (hL : R.toLevCh.Is A.μ0) (hF : R.IsFam) (t : T0) (PP : Pl D.host.E) (k : D.host.Eˣ) :
    (((R.xiH t).locK PP k : ℂˣ) : ℂ) ∈ D.what₂.embLL.toRatAlgHom.fieldRange := by
  obtain ⟨_, _, _, hT⟩ := hF.tie
  exact GlobalTheory.TwistValues.xiH_locK_mem R hL hF.pl_onto hF.muVal hT.ok ⟨0, lt_of_lt_of_le two_pos D.R.two_le_m⟩ t PP k
end GlobalTheory.PinsOverField
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinsOverField
open GlobalTheory.CoverHalf GlobalTheory.TwistField GlobalTheory.PinnedData
open scoped nonZeroDivisors
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (i : Fin D.R.m)
theorem solution (hL : R.toLevCh.Is A.μ0) (hF : R.IsFam) (M : IntermediateField ℚ ℂ)
    (hM : M = D.what₂.embLL.toRatAlgHom.fieldRange) {b : ℕ} {B₀ : Ideal (𝓞 D.host.E) → M}
    (h₀ : BIs R i M.val.toRingHom A.μ0 b B₀) (t : T0) {bad : ℕ} (hb : b ∣ bad) :
    ∃ B : Ideal (𝓞 D.host.E) → M, BIs R i M.val.toRingHom t bad B := by
  have key : ∀ v : HeightOneSpectrum (𝓞 D.host.E), ((bad : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal →
      (((R.C.mu0 i * R.xiH t * R.C.eta⁻¹).val v : ℂˣ) : ℂ) * ((Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ∈ M := by
    intro v hv
    have hv' : ((b : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal := fun h => hv (by
      obtain ⟨c, rfl⟩ := hb
      rw [Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ h)
    have h1 := h₀ v.asIdeal v.ne_bot (by
      by_contra hne
      exact hv' (v.isMaximal.eq_of_le hne le_sup_left ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rw [GlobalTheory.Mem.BVal.onId_prime, hL.xi_base, mul_one] at h1
    have h2 : (((R.xiH t).val v : ℂˣ) : ℂ) ∈ M := hM ▸ locK_mem R hL hF t v _
    have h4 : M.val.toRingHom (B₀ v.asIdeal) ∈ M := (B₀ v.asIdeal).2
    rw [h1] at h4
    have h3 := mul_mem h2 h4
    convert h3 using 1
    rw [mul_right_comm (R.C.mu0 i), Formalism.L2.Host.HChar.val_mul, Units.val_mul]
    ring
  classical
  refine ⟨fun cc => if h : cc ≠ ⊥ ∧ cc ⊔ Ideal.span {((bad : ℕ) : 𝓞 D.host.E)} = ⊤ then
    ⟨_, GlobalTheory.Mem.BVal.mem_of_primes _ M _ key cc h.1 h.2⟩ else 0, fun cc h0 h1 => ?_⟩
  simp only [dif_pos (And.intro h0 h1)]
  rfl
