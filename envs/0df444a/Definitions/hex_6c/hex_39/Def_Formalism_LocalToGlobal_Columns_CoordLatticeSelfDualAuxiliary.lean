-- Prove2me | Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
-- name    : Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:24:54.413481+00:00
-- url     : https://prove2.me/theorems/6c39ad9c-34d1-59a5-abcd-853280ccd3f9
-- title:
--   Coord Lattice Self Dual Auxiliary
-- statement:
--   Definitions and structural lemmas for Coord Lattice Self Dual Auxiliary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualAuxiliary.lean

import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Definitions.hex_84.hex_21.Def_Formalism_LocalToGlobal_Columns_LastVectorMemSpan
import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat
import Theorems.hex_14.hex_7f.Thm_Formalism_L2_Col_hp_baseLb_empty
import Theorems.hex_3e.hex_9b.Thm_Formalism_L2_Col_th_map_span_std
import Theorems.hex_7a.hex_7c.Thm_Formalism_L2_Col_th_reL_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d)
theorem gram_eq_one_of_standard (hS : SpStd d.toColBase) : d.sp.X'.gram = 1 := by
  refine Matrix.ext fun x y => ?_
  show d.sp.X'.hT (d.sp.X'.frame x) (d.sp.X'.frame y) = _
  rw [hS.P_on, Matrix.one_apply]
theorem coordLattice_selfDual_auxiliary (hS : SpStd d.toColBase) : Formalism.L2.Herm.crdLat d.sp.X' d.sp.X'.L0 = stdLat d.X.E d.sp.X'.rank := by
  unfold Formalism.L2.Herm.crdLat
  rw [hS.selfDual_span_frame_auxiliary]
  refine th_map_span_std (Formalism.L2.Herm.crd d.sp.X') _ (Equiv.refl _) fun a => ?_
  funext j
  show d.sp.X'.frame.equivFun (d.sp.X'.frame a) j = _
  rw [Basis.equivFun_self, Pi.single_apply]
  congr 1
  exact propext eq_comm
theorem hp_crdLat_map (L : Submodule (𝓞 d.host.E) (Fin (d.R.N d.R.m - 1) → d.host.E)) :
    Formalism.L2.Herm.crdLat d.sp.X' (L.map (((CF.crdP (d.colRec a)).symm :
      (Fin (d.R.N d.R.m - 1) → d.host.E) →ₗ[d.host.E] d.sp.X'.V).restrictScalars (𝓞 d.host.E))) =
      Formalism.L2.Forms.reL (CF.rankP (d.colRec a)).symm L := by
  unfold Formalism.L2.Herm.crdLat Formalism.L2.Forms.reL
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  funext j
  show d.sp.X'.frame.equivFun ((CF.crdP (d.colRec a)).symm x) j = _
  unfold CF.crdP
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl
def hCrdP (u : d.what₂.Word) : HCrdP d.X (d.R.N d.R.m - 1) fun c : PCl d => (d.reprP c).1.N where
  n' := d.sp.X'.rank
  hn := CF.rankP (d.colRec a)
  J := d.sp.X'.gram
  hJ := gram_eq_one_of_standard hS
  l0 := Formalism.L2.Herm.crdLat d.sp.X' d.sp.X'.L0
  hl0 := by rw [hp_baseLb_empty, th_reL_std, coordLattice_selfDual_auxiliary hS]
  lat := fun c => Formalism.L2.Herm.crdLat d.sp.X' (hqLatP (parabolicClassAgreement a hS hH hP u) c)
  hlat := fun c => hp_crdLat_map a _
def hermPackP (u : d.what₂.Word) :=
  levPackP d.sp.cm d.hPr d.σ₀ d.levP.inv d.reprP hP (fun c => (ptGSD (Pr := d.Pr) d.W d.levP).outSec.spec c) (hCrdP a hS hH hP u)
set_option maxHeartbeats 4000000 in

def levelExponentAtT (u : d.what₂.Word) : AtTXp (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi) :=
  xpOf (tildeLatticeAgreement a hS hH hP u)
    (LevPackP.toStep (S := d.sp.X') (lat := hqLatP (parabolicClassAgreement a hS hH hP u)) (hermPackP a hS hH hP u))
    (LevPackP.toCls (S := d.sp.X') (lat := hqLatP (parabolicClassAgreement a hS hH hP u)) (hermPackP a hS hH hP u))
end Formalism.L2.Col


