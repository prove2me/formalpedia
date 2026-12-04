-- Prove2me | Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:49:59.110223+00:00
-- url     : https://prove2.me/theorems/3201cc9a-6b68-5eff-8750-970a9a68beae
-- title:
--   Step Zero Classes Bijective Same Deco
-- statement:
--   Definitions and structural lemmas for Step Zero Classes Bijective Same Deco, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
namespace GlobalTheory.Mem.Col2.ClsZero
section Canon
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG)
def canon (d : DecoSet X.E n ST SG) : DecoSet X.E n ST SG :=
  Classical.epsilon (p := fun d' => ∃ (γ : UF X.E n) (k : Λ.grp),
    d' = ((γ, (k.1 : GLG X.E n SG)) : UF X.E n × GLG X.E n SG) • d) (h := ⟨d⟩)
end Canon
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
end GlobalTheory.Mem.Col2.ClsZero
end


