-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.thetaUpInV0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:09:37.237008+00:00
-- url     : https://prove2.me/submissions/711b4979-b020-40c2-89ec-199b282394e3

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_b1.hex_84.Thm_Formalism_MainNotions_PrimeDegreeVariant_thetaUpInV0_level_of
import Theorems.hex_dc.hex_90.Thm_Formalism_MainNotions_PrimeDegreeVariant_inj_of_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
    [FiniteDimensional ℂ EE] (S : RowSide D EE) (P : Pair D.what₂.LL (G0g D.nd))
    (j : S.RR.V →ₗ[D.what₂.LL] Y.sK.RR.V) (hc : IdempotentCentral D) (h1 : Conclusion1 Y) (he : ExponentBlockSplitting Y)
    (hT : LevelIn Y S P j) : ThetaUpInV0Side S := by
  obtain ⟨aE, aA, hE, hA, hio, hth, hcen, -⟩ := hT
  have hc' : D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) := hc
  have hK := thetaUpInV0_level_of Y hc' h1 he
  intro μ y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  show S.thetaUp μ x ∈ LinearMap.range (S.eOp μ)
  refine LinearMap.mem_range.mpr ⟨S.thetaUp μ x, ?_⟩
  apply inj_of_normSq P.H (aA μ) (hA μ)
  have hKx : Y.sK.thetaUp μ (aE x) ∈ LinearMap.range (Y.sK.eOp μ) :=
    hK μ (LinearMap.mem_range_self _ _)
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hKx
  have hidem : Y.sK.eOp μ (Y.sK.thetaUp μ (aE x)) = Y.sK.thetaUp μ (aE x) := by
    rw [← hz, ← LinearMap.comp_apply, Y.sK.eOp_idem μ]
  rw [Y.sK.eOp_tie μ, dif_pos hc'] at hidem
  rw [S.eOp_tie μ, dif_pos hc', hcen μ, hth μ x]
  exact hidem
end Formalism.MainNotions.PrimeDegreeVariant
