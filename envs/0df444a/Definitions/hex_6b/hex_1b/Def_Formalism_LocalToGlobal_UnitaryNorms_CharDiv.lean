-- Prove2me | Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
-- name    : Formalism_LocalToGlobal_UnitaryNorms_CharDiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:22:17.073835+00:00
-- url     : https://prove2.me/theorems/6b1b4566-df0b-455d-a0cb-30c468309fca
-- title:
--   Char Div
-- statement:
--   Definitions and structural lemmas for Char Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharDiv.lean

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
def TupTied.InQ' {D : D7} {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch) (μ : D.what₂.Tup)
    (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∃ w ∈ aboveF (L := D.host.E) D.host.F v, ¬ (Tp.xi μ).UnrAt w
structure DivisorCharacterCompatibility (D : D7) (C : CharFrame D) (nch : NChoice D) (Tp : TupTied D C nch) (Z : DivX D) where
  Qp_iff : ∀ μ p, p ∈ Z.Qp μ ↔ p.Prime ∧ ∃ w, OverP D.host p w ∧ ¬ (Tp.xi μ).UnrAt w
  eQPl : ∀ μ, Z.QPl μ ≃ {v : HeightOneSpectrum (𝓞 D.host.F) // Tp.InQ' μ v}
  qv_eq : ∀ μ v, Z.qv μ v = Ideal.absNorm (eQPl μ v).1.asIdeal
end Formalism.L2.Host


