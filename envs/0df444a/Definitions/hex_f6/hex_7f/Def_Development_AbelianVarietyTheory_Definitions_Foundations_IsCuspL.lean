-- Prove2me | Definitions.hex_f6.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsCuspL
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_IsCuspL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:57.71078+00:00
-- url     : https://prove2.me/theorems/f67f7df3-db0f-558e-9ff7-96e1abe4dc92
-- title:
--   Is Cusp L
-- statement:
--   Definitions and structural lemmas for Is Cusp L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsCuspL.lean

import Mathlib
import Definitions.hex_e2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsAlgChar
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Wt
variable {F : Type} [Field F] [NumberField F]
def IsCuspL (n : ℕ) (sat : HeightOneSpectrum (𝓞 F) → Multiset ℂˣ → Prop) (inf : (F →+* ℂ) → Multiset ℂ → Prop)
    (loc : ∀ w : HeightOneSpectrum (𝓞 F), SmIrr (GL (Fin n) (w.adicCompletion F)) → Prop) : Prop :=
  (∃ (_ : IsTotallyComplex F) (π : CuspSub F n), sat = (CG.mk π).HasSat ∧ inf = π.HasInfChar ∧ loc = π.IsLocComp) ∨
    ∃ (_ : IsTotallyReal F) (π : TR.CuspSub F n), sat = π.HasSat ∧ inf = (fun τ => π.HasInfChar (InfinitePlace.mk τ)) ∧
      loc = π.IsLocComp
end UpperTheory.V.Wt


