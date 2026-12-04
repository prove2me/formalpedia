-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Geo.idOffIneq_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:50.970338+00:00
-- url     : https://prove2.me/submissions/6fb08366-8a5d-47e8-85fa-a145f1fff588

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_03.hex_9f.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_kset_star_mul
import Theorems.hex_f0.hex_7c.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_tens_inequiv
import Theorems.hex_99.hex_2a.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_sAt_mem
import Theorems.hex_13.hex_2f.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_matW_sAt_self
import Theorems.hex_c4.hex_f3.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_uS_ne
import Theorems.hex_2c.hex_90.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_piU_sAt
import Theorems.hex_db.hex_aa.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_sAt_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.IdBlocks2.Geo
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.IdBlocks2.Geo
theorem _root_.solution (hL : IdOffLift F0 F0' what₂ rows' (X := X)) :
    Formalism.L2.SG.TermOp.IdBlocks.IdOffIneq F0 F0' what₂ rows' (X := X) := by
  intro hu t ht T hT
  obtain ⟨v⟩ : Nonempty (InfinitePlace X.B.I.F) := inferInstance
  obtain ⟨A, hA, hAl⟩ := hL hu t ht v
  have hne : (fun i => ((D.hcW u (X.pl v)).u i : ℝ)) ≠ (fun i => ((D.hcW u' (X.pl v)).u i : ℝ)) :=
    Formalism.L2.SG.Pf.IdBlocks2.Geo.uS_ne hu (X.pl v)
  have hrep := X.piU_rep u
  refine Formalism.L2.SG.Pf.IdBlocks2.HW.tens_inequiv (X.tensU u) (X.tensU_inner u) (X.tensU_span u)
    (X.tensU u') (X.tensU_inner u') (X.tensU_span u') ((Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf)
    (fun s => (X.piU u s : X.Vpi u →ₗ[ℂ] X.Vpi u))
    (fun s => (X.piU u' (t.pt.1⁻¹ * s * t.pt.1) : X.Vpi u' →ₗ[ℂ] X.Vpi u'))
    (fun s hs p q => hrep.2.2.1 s (hinf_le_sinf X u s hs) p q) v (X.piLoc u v) (X.piLoc u' v)
    (X.piLoc_type u v) (X.piLoc_type u' v) hne A hA ?_ T hT
  intro g hg
  have hgu := Formalism.L2.SG.Pf.IdBlocks2.HW.kset_star_mul hg
  refine ⟨sAt X u v g hgu, sAt_mem X u v g hgu, fun x => piU_sAt X u v g hgu x, fun x => ?_⟩
  have := hAl (sAt X u v g hgu) (sAt_mem X u v g hgu) (fun w hw => sAt_ne X u v w hw g hgu) x
  rw [matW_sAt_self] at this
  exact this
end Formalism.L2.SG.Pf.IdBlocks2.Geo
