-- Prove2me | solution 1 for Formalism.IndefR.Cx.part_iff_rows3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:22:57.869863+00:00
-- url     : https://prove2.me/submissions/1234a58e-c62c-4c93-97e3-fa2a6bea4e33

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
import Theorems.hex_30.hex_42.Thm_Formalism_IndefR_Cx_coordinates_mem_subspace
import Theorems.hex_1d.hex_32.Thm_Formalism_IndefR_Cx_CxData_jR_opR
import Theorems.hex_09.hex_3d.Thm_Formalism_IndefR_Cx_CxData_theta_jR_inj
import Theorems.hex_ee.hex_ba.Thm_Formalism_IndefR_Cx_mem_eigSum_iff_map
import Theorems.hex_12.hex_8d.Thm_Formalism_L2_DIV_DefFam3_stable3_rows
import Theorems.hex_3e.hex_de.Thm_Formalism_L2_DIV_InertDat3_inert_part_eq_comap
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_DIV_InertDat3_splitOver_opAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
namespace Formalism.IndefR.Cx
theorem _root_.solution (hR : X.KFormR) (hst : X.zs.Stable) {s : ℕ} (hOk : A3.fam3.Ok3 s)
    {hE : ∀ t, (A3.rowI t).OpIx → Module.End ℂ X.EE} (hH : HeckeIntertwiningDefinite A3 X hE) (p : A3.fam3.base3.Ix)
    (ℓ : Lvl K G) (y : Fin ((A3.fam3.F.R A3.fam3.F.μ0).dZ ℓ (X.Z A3.fam3.F.μ0)) → K) :
    y ∈ (A3.fam3.RI A3.fam3.F.μ0).part3 ℓ (X.Z A3.fam3.F.μ0) p.1 ↔
      X.Θ A3.fam3.F.μ0 (X.jR A3.fam3.F.μ0 ((A3.fam3.F.R A3.fam3.F.μ0).toF ℓ (X.Z A3.fam3.F.μ0) y)) ∈ X.EEp p := by
  have : FiniteDimensional K (A3.fam3.F.R A3.fam3.F.μ0).S.Forms := Module.Finite.of_basis (A3.fam3.F.R A3.fam3.F.μ0).S.basis
  rw [InertDat3.inert_part_eq_comap, Submodule.mem_comap, InertDat3.inertTypeEigenspaceSum, hH.parts p]
  exact mem_eigSum_iff_map ((X.Θ A3.fam3.F.μ0).comp (X.jR A3.fam3.F.μ0)) (hOk.what₂ _).comm
    (InertDat3.splitOver_opAll _ (hOk.ok2.what₂ _) (hOk.what₂ _)) hH.comm
    (fun i v => by
      show X.Θ _ (X.jR _ (A3.fam3.amb3.opR _ (Sum.inl i) v)) = _
      rw [X.jR_opR hR, hH.intw]; rfl)
    (DefFam3.stable3_rows hst A3.fam3.F.μ0) (fun z hz h0 => X.theta_jR_inj hR _ z hz h0) _ (coordinates_mem_subspace ℓ _ y)
end Formalism.IndefR.Cx
