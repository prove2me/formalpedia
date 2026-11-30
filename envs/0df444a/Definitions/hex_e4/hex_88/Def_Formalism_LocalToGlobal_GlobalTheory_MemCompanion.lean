-- Prove2me | Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
-- name    : Formalism_LocalToGlobal_GlobalTheory_MemCompanion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:04:06.993741+00:00
-- url     : https://prove2.me/theorems/e488a1e7-cce4-45d4-8819-090a3fcacd6e
-- title:
--   Mem Companion
-- statement:
--   Definitions and structural lemmas for Mem Companion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemCompanion.lean

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_base_lattice_self_dual
import Theorems.hex_0c.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_isLat_lat
import Theorems.hex_48.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_Comp_dl_mapQ
import Theorems.hex_56.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_Comp_hform_mulVec_rect
import Theorems.hex_f7.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_dl
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single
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
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}
def Coord.Q (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) : Matrix (Fin N) n E :=
  LinearMap.toMatrix' ((K.κ.symm.trans co : (n → E) ≃ₗ[E] (Fin N → E)) : (n → E) →ₗ[E] (Fin N → E))
def Coord.Q' (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) : Matrix n (Fin N) E :=
  LinearMap.toMatrix' ((co.symm.trans K.κ : (Fin N → E) ≃ₗ[E] (n → E)) : (Fin N → E) →ₗ[E] (n → E))
theorem Coord.Q_mulVec (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) (v : n → E) :
    K.Q co *ᵥ v = co (K.κ.symm v) := by
  unfold Coord.Q
  rw [LinearMap.toMatrix'_mulVec]
  rfl
theorem Coord.Q_mul_Q' (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) : K.Q co * K.Q' co = 1 := by
  unfold Coord.Q Coord.Q'
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro v
  simp
theorem hform_one (x y : Fin N → E) : hform (hc.sig : E →+* E) (1 : Matrix (Fin N) (Fin N) E) x y = stdH E N x y := by
  unfold hform stdH
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, mul_one]; rfl
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem Coord.hQ (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E))
    (hco : ∀ x y, stdH E N (co x) (co y) = S.hT x y) :
    cT (hc.sig : E →+* E) (K.Q co) * (1 : Matrix (Fin N) (Fin N) E) * K.Q co = K.J := by
  ext i j
  have h1 := hform_single (hc.sig : E →+* E) (cT (hc.sig : E →+* E) (K.Q co) * (1 : Matrix (Fin N) (Fin N) E) * K.Q co) i j
  have h2 := hform_single (hc.sig : E →+* E) K.J i j
  rw [← h1, ← h2, ← hform_mulVec_rect, hform_one, K.Q_mulVec, K.Q_mulVec, hco, K.form,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
theorem isLat_mapQ {m : Type} [Fintype m] [DecidableEq m] (Q : Matrix m n E) (Q' : Matrix n m E) (h1 : Q * Q' = 1)
    {M : Submodule (𝓞 E) (n → E)} (hM : IsLat M) : IsLat (mapQ Q M) := by
  refine ⟨Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 hM.1).map _), ?_⟩
  rw [eq_top_iff]
  intro y _
  have h2 : Q' *ᵥ y ∈ Submodule.span E (M : Set (n → E)) := by rw [hM.2]; trivial
  have h3 : Q *ᵥ (Q' *ᵥ y) ∈ (Submodule.span E (M : Set (n → E))).map (Matrix.mulVecLin Q) := ⟨_, h2, rfl⟩
  rw [mulVec_mulVec, h1, one_mulVec, Submodule.map_span] at h3
  exact h3
theorem Coord.isSDLat (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E))
    (hco : ∀ x y, stdH E N (co x) (co y) = S.hT x y) {M : Submodule (𝓞 E) (n → E)} (hM : IsLat M)
    (hsd : dl hc.sig K.J M = M) : IsSDLat E N (mapQ (K.Q co) M) := by
  have h := isLat_mapQ (K.Q co) (K.Q' co) (K.Q_mul_Q' co) hM
  refine ⟨Module.Finite.iff_fg.1 h.1, h.2, fun y => ?_⟩
  have h1 := dl_mapQ hc.sig K.J (K.Q co) (K.Q' co) (K.Q_mul_Q' co) (K.hQ co hco) M
  rw [hsd] at h1
  conv_lhs => rw [← h1]
  rw [mem_dl]
  constructor
  · intro h2 x hx
    rw [← hform_one (hc := hc)]
    exact h2 x hx
  · intro h2 x hx
    rw [hform_one]
    exact h2 x hx
def Coord.StandardHermitianLattice (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E))
    (hco : ∀ x y, stdH E N (co x) (co y) = S.hT x y) : SDLat E N :=
  ⟨mapQ (K.Q co) (K.lat S.L0), K.isSDLat co hco (K.isLat_lat S.standardTuple_isLattice) K.base_lattice_self_dual⟩
end Formalism.L2.GlobalTheoryTheory.Comp
end


