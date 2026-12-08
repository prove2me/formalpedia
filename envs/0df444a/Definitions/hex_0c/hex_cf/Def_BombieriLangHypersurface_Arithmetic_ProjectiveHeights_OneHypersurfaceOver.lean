-- Prove2me | Definitions.hex_0c.hex_cf.Def_BombieriLangHypersurface_Arithmetic_ProjectiveHeights_OneHypersurfaceOver
-- name    : BombieriLangHypersurface_Arithmetic_ProjectiveHeights_OneHypersurfaceOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:15.304479+00:00
-- url     : https://prove2.me/theorems/0ccf407b-af11-5838-8629-b6d49ff32025
-- title:
--   One-hypersurface height statement over a variety
-- statement:
--   A Prop parametrized by $G$: for sized data on a projective variety over a number field, a one-hypersurface height conclusion holds.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:154

import Mathlib
import Definitions.hex_fd.hex_2d.Def_BombieriLangHypersurface_Arithmetic_DivisorialModels_OneHypersurface
import Definitions.hex_43.hex_c9.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.ProjectiveHeights
open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting

def OneHypersurfaceOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o)) →
      Common.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k V.functionField n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0


