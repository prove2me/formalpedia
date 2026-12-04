-- Prove2me | Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T21:00:18.33347+00:00
-- url     : https://prove2.me/theorems/d35b8d3f-b2e5-5668-a170-2485daab6a26
-- title:
--   Exists Trig Polynomial Annihilating Adelic Schwartz
-- statement:
--   Definitions and structural lemmas for Exists Trig Polynomial Annihilating Adelic Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTrigPolynomialAnnihilatingAdelicSchwartz.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
namespace GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
def Lev (d : 𝓞 F) (u : κ → FiniteAdeleRing (𝓞 F) F) : Prop :=
  ∀ i, algebraMap F (FiniteAdeleRing (𝓞 F) F) ((d : F)⁻¹) * u i ∈ Ô
def Good (Φ : (κ → AF F) → ℂ) : Prop :=
  ∃ d : 𝓞 F, d ≠ 0 ∧ ∃ T : Set (κ → FiniteAdeleRing (𝓞 F) F), IsCompact T ∧
    (∀ x : κ → AF F, (fun i => (x i).2) ∉ T → Φ x = 0) ∧
    ∀ x x' : κ → AF F, (∀ i, (x i).1 = (x' i).1) → Lev d (fun i => (x i).2 - (x' i).2) → Φ x = Φ x'
def chi (ψ : AddChar (AF F) ℂ) (q : κ → AF F) : (κ → AF F) → ℂ := fun x => ψ (x ⬝ᵥ q)
def Q0 : Set (κ → AF F) := {q | ∀ i, evI F (q i) = 0}
def TP (ψ : AddChar (AF F) ℂ) : Submodule ℂ ((κ → AF F) → ℂ) := Submodule.span ℂ (chi ψ '' (Q0 (F := F) (κ := κ)))
def vecFin (u : κ → FiniteAdeleRing (𝓞 F) F) : κ → AF F := fun i => ((0 : InfiniteAdeleRing F), u i)
end GlobalTheory.FinTrig


