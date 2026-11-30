-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmGLBridge.irreducibleAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:09.234021+00:00
-- url     : https://prove2.me/submissions/9c47e5f4-fe78-4acf-a000-5a43d2ffb3fc

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_93.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IrreducibleSmoothAdmissibleGL
import Theorems.hex_4c.hex_8f.Thm_GlobalTheory_CompanionTheory_SmGLBridge_continuous_glReindex
import Theorems.hex_81.hex_d0.Thm_GlobalTheory_CompanionTheory_SmGLBridge_glReindex_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_16.hex_04.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_of_isIrreducible
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmGLBridge
namespace GlobalTheory.CompanionTheory.SmGLBridge
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      GlobalTheory.SmGL.IrreducibleAdmissible k := by
  intro k _ _ _ _ n _ _ V _ _ π hsm hirr
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let ψ : GL (Fin (Fintype.card n)) k ≃* GL n k := glReindex e
  have hψ : Continuous ψ := continuous_glReindex e
  have hψs : Continuous ψ.symm :=
    (continuous_glReindex (k := k) e.symm).congr (fun g => (glReindex_symm e g).symm)
  let π' : Representation ℂ (GL (Fin (Fintype.card n)) k) V := π.comp ψ.toMonoidHom
  have hsm' : GroundTheory.Automorphic.IsSmooth π' := by
    intro v
    have hs : (↑(GroundTheory.Automorphic.stabilizerOf π' v) : Set (GL (Fin (Fintype.card n)) k)) =
        ψ ⁻¹' {g | π g v = v} := by
      ext g
      simp only [SetLike.mem_coe, GroundTheory.Automorphic.mem_stabilizerOf, Set.mem_preimage, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [hs]
    exact (hsm v).preimage hψ
  haveI : IsSimpleOrder (Subrepresentation π) := hirr
  let f : Subrepresentation π' ≃o Subrepresentation π :=
    { toFun := fun W => ⟨W.toSubmodule, fun g v hv => by
          have h := W.apply_mem_toSubmodule (ψ.symm g) hv
          simpa [π'] using h⟩
      invFun := fun W => ⟨W.toSubmodule, fun g v hv => W.apply_mem_toSubmodule (ψ g) hv⟩
      left_inv := fun W => rfl
      right_inv := fun W => rfl
      map_rel_iff' := Iff.rfl }
  haveI : π'.IsIrreducible := f.isSimpleOrder
  have had := GroundTheory.Automorphic.Parabolic.isAdmissible_of_isIrreducible hsm'
  refine ⟨hsm, fun K hKo hKc => ?_⟩
  let K' : Subgroup (GL (Fin (Fintype.card n)) k) := K.comap ψ.toMonoidHom
  let Hm : GL (Fin (Fintype.card n)) k ≃ₜ GL n k :=
    { toEquiv := ψ.toEquiv, continuous_toFun := hψ, continuous_invFun := hψs }
  have hK'o : IsOpen (K' : Set (GL (Fin (Fintype.card n)) k)) := hKo.preimage hψ
  have hK'c : IsCompact (K' : Set (GL (Fin (Fintype.card n)) k)) := Hm.isCompact_preimage.mpr hKc
  have hfd := had.2 K' hK'c hK'o
  have heq : GlobalTheory.PRep.fixed π K = GroundTheory.Automorphic.fixedVectors π' K' := by
    ext v
    rw [GroundTheory.Automorphic.mem_fixedVectors]
    show (∀ h : ↥K, π (h : GL n k) v = ((1 : ↥K →* ℂˣ) h : ℂ) • v) ↔ _
    constructor
    · intro hv g hg
      have h1 := hv ⟨ψ g, hg⟩
      simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h1
      exact h1
    · intro hv h
      have h1 := hv (ψ.symm h) (by simpa [K'] using h.2)
      simp only [MonoidHom.one_apply, Units.val_one, one_smul]
      simpa [π'] using h1
  rw [heq]
  exact hfd
end GlobalTheory.CompanionTheory.SmGLBridge
