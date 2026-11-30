-- Prove2me | Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:04:07.936669+00:00
-- url     : https://prove2.me/theorems/5bc5e593-0b39-4278-879b-1e8534547ab8
-- title:
--   Polynomial Theta Product
-- statement:
--   Definitions and structural lemmas for Polynomial Theta Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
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
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
section Multi
variable {S : Type} [Fintype S] [DecidableEq S]
def embS (R : Type) [CommRing R] {k : ℕ} (s : S) : MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (S × Fin k) R :=
  rename fun c => (s, c)
def Th0 (R : Type) [CommRing R] (m : ℕ) (vec : S → Bool) :
    MvPolynomial (S × Fin (m + 1)) R →ₐ[R] MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) R :=
  aeval fun v => blockEmb R v.1 (Nv R m (vec v.1) v.2)
def Lin {R : Type} [CommRing R] {k : ℕ} (N : S → Matrix (Fin k) (Fin k) R) :
    MvPolynomial (S × Fin k) R →ₐ[R] MvPolynomial (S × Fin k) R :=
  aeval fun v => ∑ b, C (N v.1 v.2 b) * X (v.1, b)
def partS {k : ℕ} (μ : S × Fin k →₀ ℕ) (s : S) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c => μ (s, c)
def Ps0 (R : Type) [CommRing R] (m : ℕ) (vec : S → Bool) :
    MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) R →ₐ[R] MvPolynomial (S × Fin (m + 1)) R :=
  aeval fun v => embS R v.1 (psi R m (vec v.1) (X v.2))
end Multi
end Formalism.L2.G.Model


