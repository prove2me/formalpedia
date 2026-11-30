-- Prove2me | Definitions.hex_b4.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockInj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:57:03.159076+00:00
-- url     : https://prove2.me/theorems/b4ffe38a-89df-542e-9084-ca7acea46324
-- title:
--   Block Inj
-- statement:
--   Definitions and structural lemmas for Block Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/BlockInj.lean

import Definitions.hex_e6.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_BlockRank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
def qq (i : Fin (D.T.t + 1)) : MvPolynomial (BVar N r D.T.t) (KK O) :=
  Fin.lastCases (motive := fun _ => MvPolynomial (BVar N r D.T.t) (KK O))
    (∑ c, X (Sum.inl (Fin.castSucc D.uPos, c)) * X (xiVar N r D.T.t c))
    (fun i => ∑ c, X (Sum.inl (finPos N (D.T.pos i), c)) * X (Sum.inl (finPos N (D.T.pos i + 1), c))) i
def tauF (v : BVar N r D.T.t) : MvPolynomial (BVar N r D.T.t) (KK O) :=
  match v with
  | Sum.inl a => X (Sum.inl a)
  | Sum.inr (i, false) => X (Sum.inr (i, false))
  | Sum.inr (i, true) => X (Sum.inr (i, false)) * X (Sum.inr (i, true)) + qq (O := O) (r := r) D i
def tau : MvPolynomial (BVar N r D.T.t) (KK O) →ₐ[KK O] MvPolynomial (BVar N r D.T.t) (KK O) := aeval (tauF D)
def rhoF (v : BVar N r D.T.t) : FractionRing (MvPolynomial (BVar N r D.T.t) (KK O)) :=
  match v with
  | Sum.inl a => algebraMap _ _ (X (Sum.inl a) : MvPolynomial (BVar N r D.T.t) (KK O))
  | Sum.inr (i, false) => algebraMap _ _ (X (Sum.inr (i, false)) : MvPolynomial (BVar N r D.T.t) (KK O))
  | Sum.inr (i, true) => (algebraMap _ _ (X (Sum.inr (i, true)) : MvPolynomial (BVar N r D.T.t) (KK O)) -
      algebraMap _ _ (qq (O := O) (r := r) D i)) / algebraMap _ _ (X (Sum.inr (i, false)) : MvPolynomial (BVar N r D.T.t) (KK O))
def rho : MvPolynomial (BVar N r D.T.t) (KK O) →ₐ[KK O] FractionRing (MvPolynomial (BVar N r D.T.t) (KK O)) :=
  aeval (rhoF D)
def base (x : (Fin D.T.t → ℕ) × ℕ) (β : Fin r → ℕ) (y : MvPolynomial (Fin N × Fin r) (KK O)) :
    MvPolynomial (BVar N r D.T.t) (KK O) :=
  (∏ i, X (scalS N r D.T.t (Fin.castSucc i)) ^ x.1 i) * X (scalS N r D.T.t (Fin.last D.T.t)) ^ x.2 *
      (∏ i, X (scalZ N r D.T.t (Fin.castSucc i)) ^ D.T.z i) * X (scalZ N r D.T.t (Fin.last D.T.t)) ^ D.zPlus *
    (rename (chainEmb N r D.T.t) y * xiMon (KK O) N r D.T.t β)
def piF (v : BVar N r D.T.t) : MvPolynomial (Fin (D.T.t + 1) ⊕ Fin r) (MvPolynomial (Fin N × Fin r) (KK O)) :=
  match v with
  | Sum.inl (a, c) => Fin.lastCases
      (motive := fun _ => MvPolynomial (Fin (D.T.t + 1) ⊕ Fin r) (MvPolynomial (Fin N × Fin r) (KK O)))
      (X (Sum.inr c)) (fun a' => C (X (a', c))) a
  | Sum.inr (_, false) => 1
  | Sum.inr (i, true) => X (Sum.inl i)
def ppi : MvPolynomial (BVar N r D.T.t) (KK O) →ₐ[KK O]
    MvPolynomial (Fin (D.T.t + 1) ⊕ Fin r) (MvPolynomial (Fin N × Fin r) (KK O)) := aeval (piF D)
def eExp (x : (Fin D.T.t → ℕ) × ℕ) (β : Fin r → ℕ) : (Fin (D.T.t + 1) ⊕ Fin r) →₀ ℕ :=
  (∑ i, Finsupp.single (Sum.inl (Fin.castSucc i)) (x.1 i)) + Finsupp.single (Sum.inl (Fin.last D.T.t)) x.2 +
    ∑ c, Finsupp.single (Sum.inr c) (β c)
end
end Formalism.MainNotions.ColumnSystems.Pf


