-- Prove2me | Definitions.hex_1f.hex_27.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPointStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:04:26.457185+00:00
-- url     : https://prove2.me/theorems/1f277e64-7efa-43e5-af77-cb01b4cf14de
-- title:
--   ETPoint Statement
-- statement:
--   Definitions and structural lemmas for ETPoint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ETPointStatement.lean

import Definitions.hex_c5.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCSt
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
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
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField Formalism.MainNotions.ModuliIntegralCharts ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
def ETSpanStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
    [Module.Finite ℤ Y] (R' : ℕ), 2 ≤ R' → ∀ (r : ℕ) (y z : Fin r → Y),
    (∀ a : Y, ∃ u ∈ Submodule.span (𝓞 E) (Set.range y), ∃ t : Y, a = u + R' • t) →
    ∀ a : Y, ∃ n : ℕ, 0 < n ∧
      n • a ∈ Submodule.span (𝓞 E) (Set.range fun b => y b + R' • z b)
def ETPointStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (cj : E → E),
    (∀ c : 𝓞 E, ∃ c' : 𝓞 E, (c' : E) = cj c) →
    ∀ w₀ : 𝓞 E, (w₀ : E) + cj w₀ = 1 →
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ →
    ∀ (D : DegData V (maximalIdeal V)) [Module (𝓞 E) D.toPre.X] (Q : D.toPre.X → ℤ), QForm.IsQ D.toPre ϖ Q →
    ∀ β : SymB cj D.toPre.X, (∀ a b, (β : D.toPre.X →ₗ[ℤ] D.toPre.X →ₗ[ℤ] ℝ) a b = QForm.bOf D.toPre Q a b) →
    (∀ a, (β : D.toPre.X →ₗ[ℤ] D.toPre.X →ₗ[ℤ] ℝ) a a = 2 * (Q a : ℝ)) →
    (∀ a, 0 ≤ (β : D.toPre.X →ₗ[ℤ] D.toPre.X →ₗ[ℤ] ℝ) a a) →
    ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v →
    ∀ (R' R₀ : ℕ), 2 ≤ R' → 2 ≤ R₀ → R₀ ∣ R' → ∀ (r : ℕ) (y : Fin r → D.toPre.X),
      (∀ a : D.toPre.X, ∃ u ∈ Submodule.span (𝓞 E) (Set.range y), ∃ t : D.toPre.X, a = u + R₀ • t) →
    ∀ (s : Fin r → Fam D.toPre F (R' ^ 2)) (w : Fin r → F),
      (∀ b (α : D.toPre.X), (∀ z : D.toPre.X, α ≠ y b + R' • z) → ∀ j, ((s b).s α).f j = 0) →
      (∀ b, NuGe D Q F v (R' ^ 2) (s b) 0) → (∀ b, ValAt0 D F v (R' ^ 2) (s b) (w b)) →
      ∀ q : ℚ, (q : ℝ) ≤ phiC cj β / (R' ^ 2 : ℝ) → ((q : ℚ) : WithTop ℚ) ≤ ∑ b, v (w b)
end Formalism.MainNotions.ModuliIntegralCharts.H1


