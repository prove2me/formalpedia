-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.tame_detAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:55.140354+00:00
-- url     : https://prove2.me/submissions/1111c656-544b-442e-9ba3-e2de4e31a7c2

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_88.hex_6f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_finE_val
import Theorems.hex_09.hex_f7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_detAt_val
import Theorems.hex_14.hex_4f.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_resS_idemAt__b28a94918f3f
import Theorems.hex_a0.hex_b9.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemUnit_exists
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {e : AE D} {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : Formalism.L2.NTheta.IsIdemAt e PP) (V : HSp D)
    {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)} (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) {χ : (AE D)ˣ →* Circle}
    {c : (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ} {k : ℤ} (hT : TameAt e PP χ c k) :
    ((χ (detAt e V g) : Circle) : ℂ) =
      ((c (Matrix.GeneralLinearGroup.det (Formalism.L2.DIV.redFn β PP (Lev.finE V g))) : ℂˣ) : ℂ) ^ k := by
  obtain ⟨y, hy⟩ := hg
  have he := hPP.1.1
  obtain ⟨e', he'⟩ : ∃ e' : Formalism.L2.Herm.intAf D.host.F D.host.E, (e' : Lev.EAf D) = toEAf D e :=
    ⟨⟨toEAf D e, toEAf_mem_intAf (idemAt_int hPP)⟩, rfl⟩
  have hidem : e' * e' = e' := Subtype.ext (by
    show (e' : Lev.EAf D) * e' = e'
    rw [he', ← map_mul, he])
  obtain ⟨d, hd⟩ : ∃ d : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ, d = Matrix.GeneralLinearGroup.det y := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := idemUnit_exists e' hidem d
  have hx1 : (1 - e) * ((detAt e V g : (AE D)ˣ) : AE D) = 1 - e := by
    rw [detAt_val he]; linear_combination (1 - (mt V g).det) * he

  have hdet : toEAf D (mt V g).det = ((d : Formalism.L2.Herm.intAf D.host.F D.host.E) : Lev.EAf D) := by
    have h1 : toEAf D (mt V g).det =
        ((Lev.finE V g : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)).det := by
      rw [finE_val, RingHom.map_det]; rfl
    rw [h1, ← hy]
    show ((β : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D)) *
      (y : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)).map
        (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype *
      ((β⁻¹ : GL (Fin V.rank) (Lev.EAf D)) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D))).det = _
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.det_one, one_mul, hd]
    exact (RingHom.map_det (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype _).symm
  have hxu : toEAf D ((detAt e V g : (AE D)ˣ) : AE D) =
      (((u : Formalism.L2.Herm.intAf D.host.F D.host.E)) : Lev.EAf D) := by
    rw [detAt_val he, map_add, map_mul, map_sub, map_one, hdet, ← he', hu]
    rfl
  have hU : Units.map (Formalism.L2.DIV.resS D.host.F PP).toMonoidHom u =
      Matrix.GeneralLinearGroup.det (Formalism.L2.DIV.redFn β PP (Lev.finE V g)) := by
    apply Units.ext
    show Formalism.L2.DIV.resS D.host.F PP (u : Formalism.L2.Herm.intAf D.host.F D.host.E) = _
    rw [hu]
    show Formalism.L2.DIV.resS D.host.F PP (e' * d + (1 - e')) = (Formalism.L2.DIV.redFn β PP (Lev.finE V g) : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.DIV.kP PP)).det
    rw [map_add, map_mul, map_sub, map_one, resS_idemAt' hPP e' he', one_mul,
      sub_self, add_zero, ← hy,
      Formalism.L2.DIV.redFn_frGL, hd]
    exact RingHom.map_det (Formalism.L2.DIV.resS D.host.F PP) _
  rw [hT (detAt e V g) u hx1 hxu, hU]
end Formalism.IndefR.Fin.LevelGroupLemmas
