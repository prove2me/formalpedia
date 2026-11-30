-- Prove2me | Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:27.88468+00:00
-- url     : https://prove2.me/theorems/e65b630d-cecb-4bf5-b625-7361e09b2306
-- title:
--   Block Rank
-- statement:
--   Definitions and structural lemmas for Block Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockRank.lean

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r] (D : BlockData N)
def pre (x : (Fin D.T.t → ℕ) × ℕ) : MvPolynomial (BVar N r D.T.t) (KK O) :=
  (∏ i, D.Ehat O (r := r) i ^ x.1 i) * D.Eplus O (r := r) ^ x.2 *
      (∏ i, X (scalZ N r D.T.t (Fin.castSucc i)) ^ D.T.z i) * X (scalZ N r D.T.t (Fin.last D.T.t)) ^ D.zPlus
def xiExp (N r t : ℕ) (β : Fin r → ℕ) : BVar N r t →₀ ℕ := ∑ c, Finsupp.single (xiVar N r t c) (β c)
def xiMon (K : Type) [CommRing K] (N r t : ℕ) (β : Fin r → ℕ) : MvPolynomial (BVar N r t) K :=
  monomial (xiExp N r t β) 1
def ell (x : (Fin D.T.t → ℕ) × ℕ) (β : Fin r → ℕ) :
    MvPolynomial (Fin N × Fin r) (KK O) →ₗ[KK O] MvPolynomial (BVar N r D.T.t) (KK O) :=
  LinearMap.mulLeft (KK O) (pre (O := O) D x) ∘ₗ LinearMap.mulRight (KK O) (xiMon (KK O) N r D.T.t β) ∘ₗ
    (rename (chainEmb N r D.T.t)).toLinearMap
open Classical in

def Lv : Finset ((Fin D.T.t → ℕ) × ℕ) :=
  ((Fintype.piFinset fun i => Finset.range (D.LL.deg (D.letterAt (D.T.pos i)) + 1)) ×ˢ
    Finset.range (D.B + 1)).filter fun x => D.LevelOK x.1 x.2
def IF : Finset (Σ _ : (Fin D.T.t → ℕ) × ℕ, Fin r → ℕ) :=
  (Lv D).sigma fun x => Finset.Nat.antidiagonalTuple r (D.B - x.2)
abbrev Yx (i : Σ _ : (Fin D.T.t → ℕ) × ℕ, Fin r → ℕ) :
    Submodule (KK O) (MvPolynomial (Fin N × Fin r) (KK O)) :=
  Yjt (KK O) (r := r) (D.lettersAt i.1.1 i.1.2) D.T.J D.T.thr
instance (LL : ChainLetters N) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) :
    FiniteDimensional (KK O) (Yjt (KK O) (r := r) LL J M) :=
  haveI : FiniteDimensional (KK O) (chPol (KK O) r LL) := Formalism.MainNotions.G.Joints.isoPol_finDim (K := KK O) (r := r) LL.deg
  Submodule.finiteDimensional_of_le (inf_le_left : Yjt (KK O) (r := r) LL J M ≤ chPol (KK O) r LL)
def Ltot : (∀ i : ↥(IF (r := r) D), ↥(Yx (O := O) D i.1)) →ₗ[KK O] MvPolynomial (BVar N r D.T.t) (KK O) :=
  LinearMap.lsum (KK O) _ (KK O) fun i => ell D i.1.1 i.1.2 ∘ₗ (Yx (O := O) D i.1).subtype
end
def RestInj : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (N r : ℕ) [NeZero r] (D : BlockData N),
    Function.Injective (Ltot (O := O) (r := r) D)
end Formalism.MainNotions.ColumnSystems.Pf


