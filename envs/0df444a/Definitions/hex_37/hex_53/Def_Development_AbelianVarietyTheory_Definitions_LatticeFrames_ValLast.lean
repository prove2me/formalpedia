-- Prove2me | Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:34:06.814129+00:00
-- url     : https://prove2.me/theorems/375318ff-d93d-501e-b276-fbf42db8e503
-- title:
--   Val Last
-- statement:
--   Definitions and structural lemmas for Val Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ValLast.lean

import Mathlib
import Definitions.hex_39.hex_16.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsBiSmooth
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeeSaw
variable {D : D7}
namespace Dat
variable {u : D.what₂.Word} (d : Dat D u)
def CommTo : Prop :=
  ∀ j, j ≤ D.R.m → ∃ (U : Col D u 0 →ₗ[ℂ] Col D u 0) (c : ℂ), (∀ ψ ∈ (D.mem u).A.Mram, U ψ ∈ (D.mem u).A.Mram) ∧
    (∀ ψ ∈ (D.mem u).A.Mram, U ψ = 0 → ψ = 0) ∧
    ∀ ψ ∈ (D.mem u).A.Mram, d.S j (GlobalTheory.Core.Rk.colTo (D.mem u).C j ψ) = c • GlobalTheory.Core.Rk.colTo (D.mem u).C j (U ψ)
structure LawsT : Prop where
  base : d.Base
  topOK : CoCpt D.sp.X'
  supp1 : d.Supp1
  supp2 : d.Supp2
  val : d.ValS
  valLast : d.ValLastS
  kerLift : d.KerLift
  perLast : d.PerLast
  topOnto : d.TopOnto
  rdLaw : d.RdLaw
  stab : d.Stab
  comm : d.CommTo
  bot : d.Bot
end Dat
def SeeSawT (D : D7) (u : D.what₂.Word) : Prop := ∃ d : Dat D u, d.LawsT
end GlobalTheory.SeeSaw
end


