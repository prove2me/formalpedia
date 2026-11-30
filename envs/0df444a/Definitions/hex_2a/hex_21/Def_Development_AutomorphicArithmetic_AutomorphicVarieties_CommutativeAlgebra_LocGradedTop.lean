-- Prove2me | Definitions.hex_2a.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LocGradedTop
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LocGradedTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:25:14.747918+00:00
-- url     : https://prove2.me/theorems/2a219cf8-aeda-5526-bbba-2faf02d11b2b
-- title:
--   Loc Graded Top
-- statement:
--   Definitions and structural lemmas for Loc Graded Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/LocGradedTop.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_e8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LocGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
theorem lc_of_fib {Γ A B : Type} [TopologicalSpace Γ] {f : Γ → A} {g : Γ → B} (hf : IsLocallyConstant f)
    (h : ∀ x y, f x = f y → g x = g y) : IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_eventually_eq] at hf ⊢
  exact fun x => (hf x).mono fun y hy => h _ _ hy
def tr {O : Type} [CommRing O] [IsLocalRing O] {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]
    {rbar : Γ →* Matrix ι ι (ResidueField O)} (T T' : TopologicalSpace Γ)
    (h : ∀ (M : Type) [Monoid M] (φ : Γ →* M), @IsLocallyConstant Γ M T φ → @IsLocallyConstant Γ M T' φ)
    {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (r : @Lift O _ _ Γ ι _ T _ _ rbar R _ _ _) :
    @Lift O _ _ Γ ι _ T' _ _ rbar R _ _ _ :=
  @Lift.mk O _ _ Γ ι _ T' _ _ rbar R _ _ _ (@Lift.hom O _ _ Γ ι _ T _ _ rbar R _ _ _ r)
    (fun a b N => by
      let φ : Γ →* Matrix ι ι (R ⧸ maximalIdeal R ^ N) :=
        (Ideal.Quotient.mk (maximalIdeal R ^ N)).mapMatrix.toMonoidHom.comp
          (@Lift.hom O _ _ Γ ι _ T _ _ rbar R _ _ _ r)
      have h1 : @IsLocallyConstant Γ _ T φ := by
        rw [@IsLocallyConstant.iff_eventually_eq Γ _ T]
        intro x
        have h2 := fun a b => (@IsLocallyConstant.iff_eventually_eq Γ _ T _).1
          (@Lift.cont O _ _ Γ ι _ T _ _ rbar R _ _ _ r a b N) x
        have h3 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => h2 a b
        exact h3.mono fun y hy => Matrix.ext fun a b => hy a b
      exact @lc_of_fib _ _ _ T' _ _ (h _ φ h1) fun x y e => congrFun (congrFun e a) b)
    (@Lift.red O _ _ Γ ι _ T _ _ rbar R _ _ _ r)


