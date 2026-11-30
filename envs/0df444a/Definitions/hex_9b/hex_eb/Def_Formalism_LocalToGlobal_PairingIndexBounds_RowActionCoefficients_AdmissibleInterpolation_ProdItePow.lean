-- Prove2me | Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T18:29:58.897682+00:00
-- url     : https://prove2.me/theorems/9beb0cc9-d40a-5fce-bff0-41a72b92e362
-- title:
--   Prod Ite Pow
-- statement:
--   Definitions and structural lemmas for Prod Ite Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ProdItePow.lean

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
namespace MiddleFrameLemmas
section Ev
variable {K : Type} [CommRing K] {n : ℕ}
end Ev
section Col
variable {K : Type} [Field K]
end Col
section GlobalTheory
variable (K : Type) [Field K] [CharZero K] (π : K) (hπ : π ≠ 0) (n : ℕ) (hn : 0 < n) (μ : Fin n → ℕ) (hμ : Antitone μ) (c : ℕ)
  (hc : ∀ t, μ t ≤ c) (ht : ℕ → ℕ) (hht : ∀ k, colH μ k = ht k) (i0 : ℕ) (sz : Fin c → ℕ) (hsz : ∀ k, sz k ≤ n)
end GlobalTheory
section Mat
variable {K : Type*} [CommRing K] {n n' : ℕ}
end Mat
section MF
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def twF (b : BX X) : X.G.P.Qq b.1 →+* X.G.Kf :=
  (X.G.P.ι b.1).comp (X.G.P.σ b.1 ^ b.2.val : X.G.P.Qq b.1 ≃+* X.G.P.Qq b.1).toRingHom
theorem NJ_pos (j : ℕ) : 0 < NJ X j := by
  show 0 < NN X.G.P.m X.t j
  unfold NN
  omega
end MF
section SrcX
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def xB {K' : Type} (j : ℕ) (x : X.FrI j → K') (b : BX X) : Fin (NJ X j) → ℕ → K' := fun a i => x ⟨b.1, (b.2, i, a)⟩
def xT {K' : Type} [CommRing K'] (j : ℕ) (b : BX X) (γ γi : Matrix (Fin (NJ X j)) (Fin (NJ X j)) K') (y : Fin (NJ X j) → ℕ → K') :
    Fin (NJ X j) → ℕ → K' :=
  if IsOddPos b.2 then mulC γ y else mulC γi.transpose y
def aS (j : ℕ) (b : BX X) (γ γi : Matrix (Fin (NJ X j)) (Fin (NJ X j)) X.G.Kf) : X.G.Kf :=
  if IsOddPos b.2 then γi.det ^ (cX X j b) else γ.det ^ (eX X j b)
end SrcX
section BlkX
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [CharZero Kc]
end BlkX
section PIX
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
end PIX
section Main
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc] [CharZero Kc]
def IstOf (j : ℕ) (J : ∀ b : BX X, Fin (cX X j b) → ℕ → Fin (NJ X (j + 1))) : X.ColCh j :=
  fun v s k i' => if hk : k < cX X j ⟨v, s⟩ then J ⟨v, s⟩ ⟨k, hk⟩ i' else ⟨0, NJ_pos X (j + 1)⟩
end Main
end MiddleFrameLemmas
end Formalism.L2.PairingIndexBounds.Ent


