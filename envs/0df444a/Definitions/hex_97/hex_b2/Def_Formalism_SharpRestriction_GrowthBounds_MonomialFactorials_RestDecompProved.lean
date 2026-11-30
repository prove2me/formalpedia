-- Prove2me | Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:06.937236+00:00
-- url     : https://prove2.me/theorems/97b22132-2945-59c2-8b24-d8db64eb00b5
-- title:
--   Rest Decomp Proved
-- statement:
--   Definitions and structural lemmas for Rest Decomp Proved, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
def cmap {K L σ : Type} [CommRing K] [CommRing L] (f : K →+ L) (y : MvPolynomial σ K) : MvPolynomial σ L :=
  ∑ m ∈ y.support, monomial m (f (y.coeff m))
def RestFunY : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* KK O) (N r : ℕ) [NeZero r]
    (LL : ChainLetters N) (q : ℕ) (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (f : KK O →+ ℚ_[p]),
    (∀ (a : ℚ_[p]) (x : KK O), f (ι a * x) = a * f x) →
    ∀ y ∈ Yjt (KK O) (r := r) LL J M, cmap f y ∈ Formalism.GM.M.Y p (r := r) (Formalism.MainNotions.G.SymmetricFormBlocks.gmL LL) J M
def RestDecomp : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] (p : ℕ) [Fact p.Prime] (ι : ℚ_[p] →+* KK O) (σ : Type)
    (y : MvPolynomial σ (KK O)),
    ∃ (n : ℕ) (b : Fin n → KK O) (f : Fin n → (KK O →+ ℚ_[p])),
      (∀ k (a : ℚ_[p]) (x : KK O), f k (ι a * x) = a * f k x) ∧
      y = ∑ k, b k • map ι (cmap (f k) y)
def RestClear : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N r : ℕ) [NeZero r] (LL : Formalism.GM.M.Letters N) (q : ℕ) (J : Fin q → ℕ)
    (M : Fin q → WithTop ℤ), ∀ F ∈ Formalism.GM.M.Y p (r := r) LL J M,
      ∃ e : ℕ, ((p : ℚ_[p]) ^ e) • F ∈ Formalism.GM.M.YZ p (r := r) LL J M
end Formalism.MainNotions.G.SymmetricFormBlocks
end


