-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.epM_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:38:52.999864+00:00
-- url     : https://prove2.me/submissions/a2ab13f9-1424-4a1b-a341-9e181a3e728c

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Theorems.hex_63.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_mul_self
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10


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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
variable {I} {s : ℕ} (hH : I.Hyp s)
include hH
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution (hρ : I.PRho) (P : Subgroup G) (ψ : P →* Kˣ) : I.epM P ψ * I.epM P ψ = I.epM P ψ := by
  obtain ⟨h1, hmul, -⟩ := hρ s hH
  let ρh : G →* Matrix (Fin I.Sg.D) (Fin I.Sg.D) K :=
    { toFun := I.ρf, map_one' := h1, map_mul' := hmul }
  have e : I.epM P ψ = Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj ρh P ψ := rfl
  rw [e]
  exact Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_mul_self ρh P ψ
end Formalism.IndefR.CxPass.In
