-- Prove2me | Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:59:21.284658+00:00
-- url     : https://prove2.me/theorems/ab221c97-6b17-5411-968d-a8546633b117
-- title:
--   Density Sums And Domination
-- statement:
--   Definitions and structural lemmas for Density Sums And Domination, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
section PolLem
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}
end PolLem
section Coarse
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]
def pairU (K : Type) [CommRing K] (r : ℕ) (S : SegData s) (l : Fin S.t) : MvPolynomial (Fin (2 * s + 1) × Fin r) K :=
  tcPairP K (chW (uTop S l)) (chE (uTop S l))
variable (O) (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (mu : ℝ) (b' : SegBlock s r)
def EhS (r : ℕ) (S : SegData s) (l : Fin S.t) : MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
  X (scalZ (2 * s + 1) r S.t (Fin.castSucc l)) * X (scalS (2 * s + 1) r S.t (Fin.castSucc l)) +
    ∑ c, X (Sum.inl (finPos (2 * s + 1) (2 * (uTop S l : ℕ)), c)) *
      X (Sum.inl (finPos (2 * s + 1) (2 * (uTop S l : ℕ) + 1), c))
def EpS (r : ℕ) (S : SegData s) : MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
  X (scalZ (2 * s + 1) r S.t (Fin.last S.t)) * X (scalS (2 * s + 1) r S.t (Fin.last S.t)) +
    ∑ c, X (Sum.inl (Fin.castSucc (⟨2 * s, by omega⟩ : Fin (2 * s + 1)), c)) * X (xiVar (2 * s + 1) r S.t c)
def uTot (r : ℕ) (S : SegData s) (ju : Fin S.t → ℕ) (jp : ℕ) (G : MvPolynomial (Fin (2 * s + 1) × Fin r) (KK O))
    (zU sU : Fin S.t → ℕ) (xf : ℕ) (γ : Fin r → ℕ) : MvPolynomial (BVar (2 * s + 1) r S.t) (KK O) :=
  (∏ l : Fin S.t, EhS O r S l ^ ju l) * EpS O r S ^ jp * rename (chainEmb (2 * s + 1) r S.t) G *
    (∏ l : Fin S.t, (X (scalZ (2 * s + 1) r S.t (Fin.castSucc l)) ^ zU l * X (scalS (2 * s + 1) r S.t (Fin.castSucc l)) ^ sU l)) *
    X (scalZ (2 * s + 1) r S.t (Fin.last S.t)) ^ xf * ∏ c, X (xiVar (2 * s + 1) r S.t c) ^ γ c
variable {O p S aTop aPlus mu b'}
end Coarse
end Formalism.MainNotions.ColumnSystems.Pf


