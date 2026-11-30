-- Prove2me | Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:06:27.416091+00:00
-- url     : https://prove2.me/theorems/242e05a2-7f89-515b-b760-f2b1bd425650
-- title:
--   Weyl Complement In Det Coeff Span
-- statement:
--   Definitions and structural lemmas for Weyl Complement In Det Coeff Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/WeylComplementInDetCoeffSpan.lean

import Definitions.hex_8c.hex_64.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_ColHLe
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le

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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
def WeylLatticeInDetCoeffSpan : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (ν : Fin n → ℕ), Antitone ν → ∀ c e : ℕ, (∀ t, ν t ≤ c) →
    weyl R n n le_rfl ν ≤ Submodule.span R (Set.range fun m : ℕ × Fin n →₀ ℕ =>
      coeff m ((Matrix.of fun a i : Fin n => gX R n a i.val).det ^ e *
        hvE (gX R n) (gY R n) c (fun k => colH ν k.val) (fun k => colH_le ν k.val)))
def WeylComplementInDetCoeffSpan : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (μ : Fin n → ℕ), Antitone μ → ∀ c : ℕ, (∀ t, μ t ≤ c) →
    weyl R n n le_rfl (fun t => c - μ t.rev) ≤ Submodule.span R (Set.range fun m : ℕ × Fin n →₀ ℕ =>
      coeff m (hvO (gX R n) (gY R n) c (fun k => colH μ k.val)))
def PairE : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ν : Fin n → ℕ), Antitone ν → ∀ c : ℕ, (∀ t, ν t ≤ c) →
    ∀ (x : Fin n → ℕ → K), ∀ Q ∈ dualWeyl K n n ν,
      fockR (hvE (fun a i => C (x a i)) (yV K n) c (fun k => colH ν k.val) (fun k => colH_le ν k.val)) Q =
        eval (fun v : Fin n × Fin n => x v.1 v.2.val) Q * fockR (hw K le_rfl ν) (hw K le_rfl ν)
def PairO : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (μ : Fin n → ℕ), Antitone μ → ∀ c : ℕ, (∀ t, μ t ≤ c) →
    ∀ (x : Fin n → ℕ → K) (I : ∀ k : Fin c, Fin (n - colH μ k.val) → Fin n),
      fockR (hvO (fun a i => C (x a i)) (yV K n) c (fun k => colH μ k.val))
          (bideterminant K (fun k : Fin c => n - colH μ k.val) (fun _ => Nat.sub_le _ _) I) =
        (∏ k : Fin c, (catM (colH μ k.val) (unitM K (I k)) x).det) *
          fockR (hw K le_rfl fun t : Fin n => c - μ t.rev) (hw K le_rfl fun t : Fin n => c - μ t.rev)
def Reorder : Prop :=
  ∀ (B : Type) [CommRing B] (r n : ℕ) (K K' : ℕ) (sz : Fin K → ℕ) (sz' : Fin K' → ℕ) (hsz : ∀ k, sz k ≤ n) (hsz' : ∀ k, sz' k ≤ n),
    (shapeDeg sz : Fin n → ℕ) = shapeDeg sz' → ∀ I : ∀ k, Fin (sz k) → Fin r,
      ∃ I' : ∀ k, Fin (sz' k) → Fin r, bideterminant B sz hsz I = bideterminant B sz' hsz' I'
def ShapeE : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℕ), Antitone ν → ∀ c : ℕ, (∀ t, ν t ≤ c) → (shapeDeg fun k : Fin c => colH ν k.val) = ν
def ShapeO : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℕ), Antitone μ → ∀ c : ℕ, (∀ t, μ t ≤ c) →
    (shapeDeg fun k : Fin c => n - colH μ k.val) = fun t : Fin n => c - μ t.rev
def DualBases : Prop :=
  ∀ (O K : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
    (n : ℕ) (ν : Fin n → ℕ), Antitone ν →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e e' : ι → MvPolynomial (Fin n × Fin n) K),
      (∀ i, e i ∈ (weyl O n n le_rfl ν).map (toK O K)) ∧ (∀ i, e' i ∈ (dualWeyl O n n ν).map (toK O K)) ∧
      (∀ i k, fockR (e i) (e' k) = if i = k then fockR (hw K le_rfl ν) (hw K le_rfl ν) else 0) ∧
      dualWeyl K n n ν ≤ Submodule.span K (Set.range e)
def FockProd : Prop :=
  ∀ (K B σ τ : Type) [CommRing K] [Fintype B] (em : B → σ → τ), (Function.Injective fun x : B × σ => em x.1 x.2) →
    ∀ F G : B → MvPolynomial σ K,
      fockR (∏ b, rename (em b) (F b)) (∏ b, rename (em b) (G b)) = ∏ b, fockR (F b) (G b)
def Interp : Prop :=
  ∀ (K τ W : Type) [Field K] [Infinite K] [AddCommGroup W] [Module K W] (S : Finset (τ →₀ ℕ)) (w : (τ →₀ ℕ) → W),
    (∀ x : τ → K, ∑ m ∈ S, (m.prod fun t k => x t ^ k) • w m = 0) → ∀ m ∈ S, w m = 0
end Formalism.L2.PairingIndexBounds.Ent


