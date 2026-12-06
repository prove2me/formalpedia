-- Prove2me | Definitions.hex_79.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxChangeIntertwine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxChangeIntertwine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:51:11.527066+00:00
-- url     : https://prove2.me/theorems/79b63aed-fdb2-50e1-93eb-8e3ea35a686f
-- title:
--   Weil Representation Darboux Change Intertwine
-- statement:
--   Definitions and structural lemmas for Weil Representation Darboux Change Intertwine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationDarbouxChangeIntertwine.lean

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
noncomputable section
namespace GlobalTheory.TowU
section Dbl
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E}
  {κ κ' : Type} [Fintype κ] [Fintype κ']
end Dbl
section Adelic
variable {F : Type} [Field F] [NumberField F]
variable {ψ : AddChar (AF F) ℂ} {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F}
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {d : Darboux B κ} {d' : Darboux B κ'}
  {s : (κ → AF F) × (κ → AF F) → (κ' → AF F) × (κ' → AF F)}
  {S : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ' → AF F) → ℂ)} {S' : ((κ' → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)}
end Adelic
end GlobalTheory.TowU
end


