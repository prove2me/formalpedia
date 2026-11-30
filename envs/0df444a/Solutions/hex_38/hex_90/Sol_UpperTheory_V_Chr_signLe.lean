-- Prove2me | solution 1 for UpperTheory.V.Chr.signLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:08:54.957255+00:00
-- url     : https://prove2.me/submissions/2bdfd9e4-d017-4db2-93a9-6bb445ced4aa

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_06.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenEigSign
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_bc.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_SignLe
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_56.hex_5c.Thm_UpperTheory_V_Base_lenEigSign
import Theorems.hex_50.hex_64.Thm_UpperTheory_V_Base_mem_eig
import Theorems.hex_db.hex_4e.Thm_UpperTheory_V_Base_selRep_of_mem
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_f5.hex_08.Thm_UpperTheory_V_Chr_clsOnto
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
private theorem aux {O W M : Type} [CommRing O] [IsDomain O] [Group W] [AddCommGroup M] [Module O M] {N : ℕ} [NeZero N]
    (H : Subgroup (ZMod N)ˣ) [HasEnoughRootsOfUnity O (Monoid.exponent ((ZMod N)ˣ ⧸ H))]
    (π : Representation O W M) (cl : W →* (ZMod N)ˣ) (hcl : Function.Surjective cl)
    (hker : ∀ g, cl g ∈ H → ∀ x, π g x = x) (h2 : IsUnit (2 : O)) (s : ℕ) (c : W) (hcc : cl c = -1)
    (T : Finset (DirichletCharacter O N)) (hT : evenSet O H s ⊆ ↑T) :
    Module.length O (Module.End.eigenspace (π c) ((-1 : O) ^ s)) ≤
      ∑ χ ∈ T, Module.length O (eig (π.comp (⊤ : Subgroup W).subtype : Representation O (⊤ : Subgroup W) M)
        ((χ.toUnitHom.comp cl).comp (⊤ : Subgroup W).subtype)) := by
  classical
  let _ : Fintype (((ZMod N)ˣ ⧸ H) →* Oˣ) := Fintype.ofFinite _
  let p : W →* (ZMod N)ˣ ⧸ H := (QuotientGroup.mk' H).comp cl
  have hp : Function.Surjective p := (QuotientGroup.mk'_surjective H).comp hcl
  have hpc : p c = QuotientGroup.mk' H (-1) := by
    show QuotientGroup.mk' H (cl c) = _
    rw [hcc]
  let f : (((ZMod N)ˣ ⧸ H) →* Oˣ) → DirichletCharacter O N := fun ψ =>
    MulChar.ofUnitHom (ψ.comp (QuotientGroup.mk' H))
  have hf : ∀ ψ, (f ψ).toUnitHom = ψ.comp (QuotientGroup.mk' H) := fun ψ =>
    MulChar.equivToUnitHom.apply_symm_apply _
  have finj : Function.Injective f := fun ψ ψ' h => by
    have h' : ψ.comp (QuotientGroup.mk' H) = ψ'.comp (QuotientGroup.mk' H) := by rw [← hf, ← hf, h]
    exact (MonoidHom.cancel_right (QuotientGroup.mk'_surjective H)).1 h'
  have key := lenEigSign O W ((ZMod N)ˣ ⧸ H) M π p hp
    (fun g hg x => hker g ((QuotientGroup.eq_one_iff _).1 hg) x) h2 c ((-1) ^ s)
    (by rw [hpc, ← map_mul]; simp) (by rw [← mul_pow]; simp)
    (Finset.univ.filter fun ψ => ψ (p c) = (-1) ^ s) (fun ψ h => by simpa using h)
  have hs : (((-1 : Oˣ) ^ s : Oˣ) : O) = (-1) ^ s := by simp
  rw [hs] at key
  refine key.trans ?_
  have hE : ∀ ψ : ((ZMod N)ˣ ⧸ H) →* Oˣ, eig π (ψ.comp p) =
      eig (π.comp (⊤ : Subgroup W).subtype : Representation O (⊤ : Subgroup W) M)
        (((f ψ).toUnitHom.comp cl).comp (⊤ : Subgroup W).subtype) := by
    intro ψ
    ext x
    rw [mem_eig, mem_eig, hf]
    exact ⟨fun h g => h g.1, fun h g => h ⟨g, trivial⟩⟩
  rw [Finset.sum_congr rfl fun ψ _ => congrArg (fun S : Submodule O M => Module.length O S) (hE ψ),
    ← Finset.sum_image (f := fun χ : DirichletCharacter O N => Module.length O
      (eig (π.comp (⊤ : Subgroup W).subtype : Representation O (⊤ : Subgroup W) M)
        ((χ.toUnitHom.comp cl).comp (⊤ : Subgroup W).subtype))) finj.injOn]
  refine Finset.sum_le_sum_of_subset fun χ hχ => ?_
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hχ
  have hψ' := (Finset.mem_filter.1 hψ).2
  refine hT ⟨fun u hu => ?_, ?_⟩
  · rw [MonoidHom.mem_ker, hf, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).2 hu, map_one]
  · have : f ψ (((-1 : (ZMod N)ˣ)) : ZMod N) = (((f ψ).toUnitHom (-1) : Oˣ) : O) := (MulChar.coe_toUnitHom _ _).symm
    rw [hf, MonoidHom.comp_apply, ← hpc, hψ', hs] at this
    simpa using this
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Chr
namespace UpperTheory.V.Chr
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [HasEnoughRootsOfUnity O (Monoid.exponent ((ZMod N)ˣ ⧸ H))], l ≠ 2 → ∀ (e s : ℕ) (c : G ℚ Ω), IsConjOm c.toRingEquiv →
          ∀ T : Finset (DirichletCharacter O N), evenSet O H s ⊆ ↑T →
          Module.length O (Module.End.eigenspace (shaRep (twist₂ l (chiO ℚ Ω l O ^ (-(e : ℤ)))) l (levH ℚ Ω H) c) ((-1 : O) ^ s)) ≤
            ∑ χ ∈ T, eigL l e (levH ℚ Ω H) (dirG ℚ Ω χ) := by
  intro Ω _ _ _ N _ H l hl O _ _ _ _ _ _ hl2 e s c hc T hT
  have h2 : IsUnit (2 : O) := by
    have := (dvrFacts l O).2.2.2.2.2.2.2.2 2 fun h =>
      hl2 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).1 h)
    simpa using this
  have hker : ∀ g, cls ℚ Ω N g ∈ H → ∀ x, shaRep (twist₂ l (chiO ℚ Ω l O ^ (-(e : ℤ)))) l (levH ℚ Ω H) g x = x :=
    fun g hg x => selRep_of_mem _ (levH ℚ Ω H) _ (g := g) (Subgroup.mem_comap.2 hg) x
  exact aux H (shaRep (twist₂ l (chiO ℚ Ω l O ^ (-(e : ℤ)))) l (levH ℚ Ω H)) (cls ℚ Ω N) (clsOnto Ω N).1
    hker h2 s c ((clsFacts ℚ Ω N).2.2.2.1 c hc) T hT
end UpperTheory.V.Chr
