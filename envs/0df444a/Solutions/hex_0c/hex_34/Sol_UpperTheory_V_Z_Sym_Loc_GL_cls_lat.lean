-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.GL.cls_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:31:26.891783+00:00
-- url     : https://prove2.me/submissions/3a44732c-2ef7-4701-abbd-a565453972e2

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_21.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeProperties_LeftMulMatrixEmbeddingDetEqNorm
import Theorems.hex_f5.hex_0c.Thm_UpperTheory_V_Z_Sym_Loc_GL_sc_comm
import Theorems.hex_7b.hex_9b.Thm_UpperTheory_V_Z_Sym_Loc_GL_kg_ent
import Theorems.hex_ab.hex_fb.Thm_UpperTheory_V_Z_Sym_Loc_GL_kg_of_inv
import Theorems.hex_84.hex_35.Thm_UpperTheory_V_Z_Sym_Loc_GL_zk_iff
import Theorems.hex_4a.hex_99.Thm_UpperTheory_V_Z_Sym_Loc_GL_lat_sc
import Theorems.hex_f6.hex_ee.Thm_UpperTheory_V_Z_Sym_Loc_GL_lat_le
import Theorems.hex_25.hex_15.Thm_UpperTheory_V_Z_Sym_Loc_GL_cls_self
import Theorems.hex_db.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_GL_cls_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.GL
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.GL
theorem _root_.solution [IsFractionRing O K] {g g' : GL (Fin 2) K} :
    cls τ (LL O τ g) = cls τ (LL O τ g') ↔ g⁻¹ * g' ∈ ZK O K := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ : LL O τ g' ∈ cls τ (LL O τ g) := h ▸ cls_self _
    rw [← lat_sc] at hs
    refine zk_iff.2 ⟨s, (sc s * g)⁻¹ * g', kg_of_inv (lat_le.1 hs.subset) ?_, ?_⟩
    · have := lat_le.1 hs.superset
      rwa [_root_.mul_inv_rev, inv_inv]
    · rw [← mul_assoc, sc_comm s (sc s * g)⁻¹]
      group
  · intro h
    obtain ⟨s, k, hk, e⟩ := zk_iff.1 h
    have e' : (sc s * g)⁻¹ * g' = k := by
      rw [sc_comm, _root_.mul_inv_rev, mul_assoc, e, inv_mul_cancel_left]
    have : LL O τ g' = LL O τ (sc s * g) := by
      refine Set.Subset.antisymm (lat_le.2 (e' ▸ kg_ent hk)) (lat_le.2 ?_)
      have := kg_ent ((KG O K).inv_mem hk)
      rwa [← e', _root_.mul_inv_rev, inv_inv] at this
    rw [this, lat_sc, cls_smul]
end UpperTheory.V.Z.Sym.Loc.GL
