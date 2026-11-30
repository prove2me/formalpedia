-- Prove2me | Definitions.hex_2e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormLineSectionPow
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormLineSectionPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T05:09:30.597167+00:00
-- url     : https://prove2.me/theorems/2e13aeb6-060f-56ff-b301-699196c6d6bf
-- title:
--   Norm Line Section Pow
-- statement:
--   Definitions and structural lemmas for Norm Line Section Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/NormLineSectionPow.lean

import Definitions.hex_d0.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IrreducibleFactorHeightBound
import Definitions.hex_57.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CoeffEvWMem
import Definitions.hex_6a.hex_bc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_PTNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
def cardUX (D N n n' : ℕ) : ℕ :=
  (n + D + 1).choose (D + 1) * (n' + (D + 2) * (N + 1)).choose ((D + 2) * (N + 1))
noncomputable def qnorm {D N : ℕ} (σ : K →+* ℂ) (F1 : MvPolynomial (UXVar D N) K) (n n' : ℕ)
    (Q : MvPolynomial (UXVar D N) (𝓞 K)) : ℝ :=
  ⨅ P : {P : MvPolynomial (UXVar D N) ℂ //
      XHom n (MvPolynomial.map σ F1 * P) ∧ UDegLE n' (MvPolynomial.map σ F1 * P)},
    ReciprocityTheory.MultiplicativeHeights.polyL2 (MvPolynomial.map (σ.comp (algebraMap (𝓞 K) K)) Q +
      MvPolynomial.map σ F1 * P.1)
noncomputable abbrev mapK {D N : ℕ} (Q : MvPolynomial (UXVar D N) (𝓞 K)) :
    MvPolynomial (UXVar D N) K :=
  MvPolynomial.map (algebraMap (𝓞 K) K) Q
namespace Data
variable (d : Data K ι Ω WT A)
noncomputable def n96' : ℕ := 8 * d.n96 * ((d.D + 2) * (d.N + 1)) * (d.D + 1) * d.del
end Data
end ReciprocityTheory.ChartRestriction.G.T0


