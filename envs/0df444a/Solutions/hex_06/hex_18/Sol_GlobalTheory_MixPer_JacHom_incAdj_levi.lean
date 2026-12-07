-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.incAdj_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:53:00.561172+00:00
-- url     : https://prove2.me/submissions/6cbb2a75-7e12-4bc3-badd-6aa252e85d17

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_d0.hex_af.Thm_GlobalTheory_MixPer_levi_inv_incAdj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) {u : GL (Fin ρ) (AE D)} (hu : u ∈ UX D ρ) :
    mt T (d.levi u) ⬝ d.incAdj S y = d.incAdj S y := by
  have h := levi_inv_incAdj d S y u⁻¹
  rwa [map_inv, inv_inv, hy _ ((UX D ρ).inv_mem hu)] at h
end GlobalTheory.MixPer.JacHom
