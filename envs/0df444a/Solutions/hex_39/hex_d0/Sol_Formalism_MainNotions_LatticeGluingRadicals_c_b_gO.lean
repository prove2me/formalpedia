-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_b_gO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:45:35.874351+00:00
-- url     : https://prove2.me/submissions/65d7b122-02ab-4c95-b707-219c01a134d7

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
import Theorems.hex_91.hex_3a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_X_iso
import Theorems.hex_1c.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_beta_mem_X
import Theorems.hex_ef.hex_3a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_La
import Theorems.hex_5e.hex_ed.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Mv_Lrep
import Theorems.hex_fa.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Mv_beta
import Theorems.hex_1e.hex_75.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_NgX
import Theorems.hex_8b.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_hT_modX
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hP : IsPair Λ F F' F'' β g)
    (hInt : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ o : 𝓞 E, S.hT x y = (o : E)) :
    ∀ x' ∈ La Λ g F F', ∀ x'' ∈ La Λ g F F'',
      ∃ o : 𝓞 E, bForm β x' x'' = (g : E) * (o : E) := by
  intro x' hx' x'' hx''
  obtain ⟨_, _, _, l, hl, m1, l', hl', m2, m3⟩ := c_mem_La.1 hx'
  obtain ⟨_, _, _, m, hm, n1, m'', hm'', n2, n3⟩ := c_mem_La.1 hx''
  have hL' : β l' ∈ Lrep Λ F'' := c_Mv_Lrep (c_Mv_beta hP) hl'
  obtain ⟨lam, hlam, ξ, hξ, ξ'', hξ'', el⟩ := c_mem_NgX ((hP.2.2.2 l' hl' l hl).1 m3)
  obtain ⟨mu, hmu, η, hη, η'', hη'', em⟩ := c_mem_NgX n3
  have E1 : S.hT x' x'' = S.hT l m := by
    have := c_hT_modX F hl.2 hm.2 m1 n1
    simpa using this
  have E2 : S.hT (β x') x'' = S.hT (β l') m'' := by
    have := c_hT_modX F'' hL'.2 hm''.2 (c_beta_mem_X hP m2) n2
    simpa using this
  have hl_eq : l = β l' + ((g : E) • lam + ξ + ξ'') := by rw [← el]; abel
  have hm_eq : m = m'' + ((g : E) • mu + η + η'') := by rw [← em]; abel
  have z1 : S.hT ξ m = 0 := (c_mem_orth.1 hm.2) ξ hξ.2
  have z2 : S.hT ξ'' m'' = 0 := (c_mem_orth.1 hm''.2) ξ'' hξ''.2
  have z3 : S.hT (β l') η'' = 0 := c_symm0 ((c_mem_orth.1 hL'.2) η'' hη''.2)
  have z4 : S.hT l η = 0 := c_symm0 ((c_mem_orth.1 hl.2) η hη.2)
  have z5 : S.hT ξ η = 0 := (c_mem_orth.1 (c_X_iso F hη.2)) ξ hξ.2
  have z6 : S.hT ξ'' η'' = 0 := (c_mem_orth.1 (c_X_iso F'' hη''.2)) ξ'' hξ''.2
  have A : S.hT l m = S.hT (β l') m + (g : E) * S.hT lam m + S.hT ξ m + S.hT ξ'' m := by
    conv_lhs => rw [hl_eq]
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      map_natCast]
    ring
  have B : S.hT (β l') m = S.hT (β l') m'' + (g : E) * S.hT (β l') mu + S.hT (β l') η
      + S.hT (β l') η'' := by
    conv_lhs => rw [hm_eq]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have Cc : S.hT ξ'' m = S.hT ξ'' m'' + (g : E) * S.hT ξ'' mu + S.hT ξ'' η + S.hT ξ'' η'' := by
    conv_lhs => rw [hm_eq]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have Dd : S.hT l η = S.hT (β l') η + (g : E) * S.hT lam η + S.hT ξ η + S.hT ξ'' η := by
    conv_lhs => rw [hl_eq]
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      map_natCast]
    ring
  obtain ⟨o1, h1⟩ := hInt lam hlam m hm.1
  obtain ⟨o2, h2⟩ := hInt ξ'' hξ''.1 mu hmu
  obtain ⟨o3, h3⟩ := hInt (β l') hL'.1 mu hmu
  obtain ⟨o4, h4⟩ := hInt lam hlam η hη.1
  refine ⟨o1 + o2 + o3 - o4, ?_⟩
  unfold bForm
  rw [E1, E2]
  have hc : ((o1 + o2 + o3 - o4 : 𝓞 E) : E) =
      S.hT lam m + S.hT ξ'' mu + S.hT (β l') mu - S.hT lam η := by
    rw [h1, h2, h3, h4]; push_cast; ring
  rw [hc]
  linear_combination A + B + Cc - Dd + z4 - z5 + z3 + z1 + z2 + z6
end Formalism.MainNotions.LatticeGluingRadicals
