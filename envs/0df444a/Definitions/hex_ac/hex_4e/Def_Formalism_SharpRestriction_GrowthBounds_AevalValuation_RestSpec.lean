-- Prove2me | Definitions.hex_ac.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_RestSpec
-- name    : Formalism_SharpRestriction_GrowthBounds_AevalValuation_RestSpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:02:18.10097+00:00
-- url     : https://prove2.me/theorems/ac4e982f-5e58-5dcc-be0d-e0e455146cc0
-- title:
--   Rest Spec
-- statement:
--   Definitions and structural lemmas for Rest Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/RestSpec.lean

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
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
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
section Defs
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) {J : ℕ} (nL : ZMod J → ℕ)
def mlOf (j : ZMod J) (y : ℤ) : ML J nL r :=
  if h : ∃ l : Fin (nL j), y = llPos Fr (segZ j) l.val then ML.ll j h.choose
  else if h : ∃ m : Fin r, y = Fr.fr (segZ j) (r - 1 - m.val) then ML.lab j h.choose
  else if h : ∃ m : Fin r, y = Fr.fr (segZ j - 1) (r - 1 - m.val) then ML.wc (j - 1) h.choose
  else ML.lab j 0
def chi (Kf : Type) [CommRing Kf] (j : ZMod J) :
    MvPolynomial (ℤ × Fin r) Kf →ₐ[Kf] MvPolynomial (ML J nL r × Fin r) Kf :=
  aeval fun v => if v.1 ∈ Fr.letters (segZ j) then X (mlOf Fr nL j v.1, v.2) else 0
def MlSpec (j : ZMod J) (y : ℤ) : Prop :=
  (∃ l : Fin (nL j), y = llPos Fr (segZ j) l.val ∧ mlOf Fr nL j y = ML.ll j l) ∨
  (∃ m : Fin r, y = Fr.fr (segZ j) (r - 1 - m.val) ∧ mlOf Fr nL j y = ML.lab j m) ∨
  (∃ m : Fin r, y = Fr.fr (segZ j - 1) (r - 1 - m.val) ∧ mlOf Fr nL j y = ML.wc (j - 1) m)
end Defs
def RestSpec : Prop :=
  ∀ (n' r : ℕ) [NeZero n'] [NeZero r] (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ →
    ∀ (J : ℕ) [NeZero J] (nL : ZMod J → ℕ), (∀ j, nL j = (Fr.LLset (segZ j)).card) →
    ∀ (j : ZMod J), ∀ y ∈ Fr.letters (segZ j), MlSpec Fr nL j y
def RestTr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n' r K m : ℕ) [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]
    (hk : m + 1 = r + K) (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → Even n' →
    ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), TieS Fr Dt →
    ∀ (A : ℤ → MvPolynomial (ℤ × Fin r) O),
      (∀ i : ℕ, i < Fr.J → A i ∈ supported O {v : ℤ × Fin r | v.1 ∈ Fr.letters i}) →
    ∀ (l : Fin n' × Fin (r + K) →₀ ℕ), IsLabel p Fr l →
    ∀ (ga : TV n' (m + 1) →₀ ℕ), PlaneEven r ga →
      levP Fr p hk Dt.nL (zPl p O hk Fr A l ga) =
        monomial (plMon Fr p hk Dt.nL (l.mapDomain (castV hk) + ga)) 1 *
          ∏ j : ZMod J, Dt.ph (chi Fr Dt.nL (KK O) j (MvPolynomial.map (algebraMap O (KK O)) (A (segZ j)))) ∧
      ∀ (j : ZMod J) (ll : Fin (Dt.nL j)) (a : Fin r), Dt.sgn j ll = false →
        plMon Fr p hk Dt.nL (l.mapDomain (castV hk) + ga) (⟨j, Sum.inl ll⟩, a) = 0
end Formalism.MainNotions.TraceSpectra


