-- Prove2me | Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspSubsetBaseForms
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:59:47.622709+00:00
-- url     : https://prove2.me/theorems/0ab562b0-aefa-57d2-a07c-6ad8f92376b3
-- title:
--   Cusp Subset Base Forms
-- statement:
--   Definitions and structural lemmas for Cusp Subset Base Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspSubsetBaseForms.lean

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoverRead.Test
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
variable {D : D7} {T : CoreJ D} {j : ℕ} {σ : T.Q.c.F →+* ℂ}
def idCov (T : CoreJ D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) (nab : NabV (T.Q.Xo j) T.Q.c) : Cover T j σ where
  c' := T.Q.c
  hle := le_rfl
  d := GlobalTheory.RawSpan.idCover nab 0
  σ₂ := σ
  U₂ := T.U j σ
  dict₂ := T.dict j σ
  cc₂ := T.cE j σ
abbrev withC (C : Cover T j σ) (cc : C.U₂.Comp → ℂ) : Cover T j σ := { C with cc₂ := cc }
end GlobalTheory.CoverRead.Test


