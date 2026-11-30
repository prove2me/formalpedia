-- Prove2me | Definitions.hex_81.hex_06.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsProbabilityMeasureAutQuotientNormalized
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_IsProbabilityMeasureAutQuotientNormalized
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:48:31.864503+00:00
-- url     : https://prove2.me/theorems/8106fd31-4579-5290-8e6b-4b7d89585c59
-- title:
--   Is Probability Measure Aut Quotient Normalized
-- statement:
--   Definitions and structural lemmas for Is Probability Measure Aut Quotient Normalized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/IsProbabilityMeasureAutQuotientNormalized.lean

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
variable {D : D7}
abbrev AutQ (V : HSp D) : Type := Quotient (QuotientGroup.rightRel (GQ V))
abbrev autMk (V : HSp D) (g : GA D V) : AutQ V := Quotient.mk _ g
def volPair (V : HSp D) : Measure (GA D V) × Set (GA D V) :=
  if h : ∃ p : Measure (GA D V) × Set (GA D V), IsVolPair D V p.1 p.2 then h.choose
  else Classical.epsilon fun p => ∃ P Q : D.what₂.Tau → ℕ, IsVolMeasG D V P Q p.1 ∧ IsFundamentalDomain (GQ V) p.2 p.1
def muQ (V : HSp D) : Measure (AutQ V) := ((volPair V).1.restrict (volPair V).2).map (autMk V)
def muQ1 (V : HSp D) : Measure (AutQ V) :=
  if muQ V Set.univ ≠ 0 ∧ muQ V Set.univ ≠ ⊤ then (muQ V Set.univ)⁻¹ • muQ V else Measure.dirac (autMk V 1)
instance isProbabilityMeasure_autQuotientNormalized (V : HSp D) : IsProbabilityMeasure (muQ1 V) := by
  unfold muQ1
  split_ifs with h
  · exact ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]⟩
  · infer_instance
end Formalism.L2.Pj


