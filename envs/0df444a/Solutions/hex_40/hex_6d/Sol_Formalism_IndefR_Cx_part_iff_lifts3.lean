-- Prove2me | solution 1 for Formalism.IndefR.Cx.part_iff_lifts3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:59.10526+00:00
-- url     : https://prove2.me/submissions/62ca9688-37af-4137-88df-eb44ecacab72

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
import Theorems.hex_30.hex_42.Thm_Formalism_IndefR_Cx_coordinates_mem_subspace
import Theorems.hex_51.hex_69.Thm_Formalism_IndefR_Cx_CxData_jL_opL
import Theorems.hex_b2.hex_e2.Thm_Formalism_IndefR_Cx_CxData_theta_jL_inj
import Theorems.hex_ee.hex_ba.Thm_Formalism_IndefR_Cx_mem_eigSum_iff_map
import Theorems.hex_29.hex_57.Thm_Formalism_L2_DIV_DefFam3_stable3_lifts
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
theorem _root_.solution (hL : X.KFormL) (hst : X.zs.Stable) {s : ℕ} (hOk : A3.fam3.Ok3 s)
    {hW : ∀ j t, (A3.liftI j t).OpIx → Module.End ℂ (X.W j)} (hH : HeckeIntertwiningLifts A3 X hW) (j : Fin m)
    (p : A3.fam3.base3.Ix) (ℓ : Lvl K G) (y : Fin ((A3.fam3.F.L j A3.fam3.F.μ0).dZ ℓ (X.Zl j A3.fam3.F.μ0)) → K) :
    y ∈ (A3.fam3.LI j A3.fam3.F.μ0).part3 ℓ (X.Zl j A3.fam3.F.μ0) (A3.fam3.tr3 j p.1) ↔
      X.θ' j A3.fam3.F.μ0 (X.jL j A3.fam3.F.μ0 ((A3.fam3.F.L j A3.fam3.F.μ0).toF ℓ (X.Zl j A3.fam3.F.μ0) y)) ∈ X.Wp j p := by
  have : FiniteDimensional K (A3.fam3.F.L j A3.fam3.F.μ0).S.Forms := Module.Finite.of_basis (A3.fam3.F.L j A3.fam3.F.μ0).S.basis
  rw [InertDat3.inert_part_eq_comap, Submodule.mem_comap, InertDat3.inertTypeEigenspaceSum, hH.parts j p]
  exact mem_eigSum_iff_map ((X.θ' j A3.fam3.F.μ0).comp (X.jL j A3.fam3.F.μ0)) (hOk.lifts _ _).comm
    (InertDat3.splitOver_opAll _ (hOk.ok2.lifts _ _) (hOk.lifts _ _))
    (hH.comm j)
    (fun i v => by
      show X.θ' _ _ (X.jL _ _ (A3.fam3.amb3.opL _ _ (Sum.inl i) v)) = _
      rw [X.jL_opL hL, hH.intw]; rfl)
    (DefFam3.stable3_lifts hst j A3.fam3.F.μ0) (fun z hz h0 => X.theta_jL_inj hL j _ z hz h0) _ (coordinates_mem_subspace ℓ _ y)
end Formalism.IndefR.Cx
