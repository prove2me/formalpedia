-- Prove2me | Definitions.hex_88.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoStmt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoStmt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:25:14.841857+00:00
-- url     : https://prove2.me/theorems/8856971e-1f5b-53c4-8fc4-87e3bb820372
-- title:
--   Kato Stmt
-- statement:
--   Definitions and structural lemmas for Kato Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoStmt.lean

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_1e.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Newform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V.Af
namespace UpperTheory.V.X
def LemmaKato : Prop :=
  ∀ (e : ℕ), 1 ≤ e → ∀ (g : Newform (2 * e + 1)) (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (ι : Qbar l ≃+* ℂ) (V : G ℚ Ω →* GL (Fin 2) (Qbar l)), Continuous V → g.Att ι V →
    ∀ (M : ℕ), 1 ≤ M → ∀ φ : G ℚ Ω →* (Qbar l)ˣ, KillsMu M φ →
      BlochKatoSelmerVanishes l (Loc.colRep (tw V (cycBar ℚ Ω l ^ e * φ)))
def LemmaKatoW : Prop :=
  ∀ (e : ℕ), 1 ≤ e → ∀ (g : Newform (2 * e + 1)) (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (ι : Qbar l ≃+* ℂ) (W : G ℚ Ω →* GL (Fin 2) (Qbar l)), Continuous W →
    ∀ (M : ℕ), 1 ≤ M → ∀ φ : G ℚ Ω →* (Qbar l)ˣ, KillsMu M φ →
      g.Att ι (tw W (cycBar ℚ Ω l ^ (-(e : ℤ)) * φ)) → BlochKatoSelmerVanishes l (Loc.colRep W)
end UpperTheory.V.X


