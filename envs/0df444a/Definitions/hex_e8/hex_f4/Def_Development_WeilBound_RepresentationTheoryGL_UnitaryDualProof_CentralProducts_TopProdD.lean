-- Prove2me | Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:13:12.727736+00:00
-- url     : https://prove2.me/theorems/e8f4224b-68e9-56a2-be15-cc2cbb6bb9d1
-- title:
--   Top Prod D
-- statement:
--   Definitions and structural lemmas for Top Prod D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/TopProdD.lean

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
namespace PositivityTheory.RgUd.Prod
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
abbrev sc (n : ℕ) (x : kˣ) : GL (Fin n) k := GeneralLinearGroup.scalar (Fin n) x
def LFin {n : ℕ} (A : GRep k n) : Prop :=
  ∀ a : A.V, ∃ U : Submodule ℂ A.V, FiniteDimensional ℂ U ∧ a ∈ U ∧ ∀ (x : kˣ), ∀ u ∈ U, A.ρ (sc n x) u ∈ U
def IsTopD (ψ : AddChar k Circle) {n h : ℕ} (π : GRep k (n + h)) : Prop :=
  Nontrivial (derivB ψ h π).V ∧ ∀ (n' h' : ℕ) (e : n + h = n' + h'), h < h' → Subsingleton (derivB ψ h' (π.cast e)).V
variable (k)
def LFDeriv : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ∀ (n j : ℕ) (π : GRep k (n + j)), IsSmooth π.ρ → IsAdmissible π.ρ →
    LFin (derivB ψ j π)
def CentralSub : Prop :=
  ∀ (n : ℕ) (A : GRep k n), IsSmooth A.ρ → LFin A → ∀ (x : kˣ) (c : ℂ) (a : A.V), a ≠ 0 → A.ρ (sc n x) a = c • a →
    ∃ (W : Subrepresentation A.ρ) (ω : kˣ →* ℂˣ), W ≠ ⊥ ∧ HasCentralChar W.toRepresentation ω ∧ (ω x : ℂ) = c
def EigProd : Prop :=
  ∀ (r t : ℕ) (A : GRep k r) (B : GRep k t), IsSmooth A.ρ → IsSmooth B.ρ → LFin A → LFin B →
    ∀ (x : kˣ) (c : ℂ) (f : (A.prod B).V), f ≠ 0 → (A.prod B).ρ (sc (r + t) x) f = c • f →
      ∃ (cA cB : ℂ), c = cA * cB ∧ (∃ a : A.V, a ≠ 0 ∧ A.ρ (sc r x) a = cA • a) ∧
        ∃ b : B.V, b ≠ 0 ∧ B.ρ (sc t x) b = cB • b
def EigFilt : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V) (ℓ : ℕ)
    (F : ℕ → Subrepresentation ρ), Antitone F → F 0 = ⊤ → F (ℓ + 1) = ⊥ → ∀ (x : kˣ) (c : ℂ) (v : V), v ≠ 0 →
      ρ (sc n x) v = c • v → ∃ i ≤ ℓ, ∃ w : (F i).toSubmodule ⧸ Submodule.comap (F i).toSubmodule.subtype (F (i + 1)).toSubmodule, w ≠ 0 ∧
        (subQuot (F i) (F (i + 1))) (sc n x) w = c • w
def PosProdD : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (r t : ℕ) (π₁ : GRep k r) (π₂ : GRep k t),
    IsSmooth π₁.ρ → π₁.ρ.IsIrreducible → IsUnitarisable π₁.ρ → IsSmooth π₂.ρ → π₂.ρ.IsIrreducible →
    IsUnitarisable π₂.ρ → ∀ (n h : ℕ) (e : r + t = n + h), IsTopD ψ ((π₁.prod π₂).cast e) →
      ∀ (n' j : ℕ) (e' : r + t = n' + j), j < h → ∀ x : kˣ, nabs k x < 1 → ∀ (v : (derivB ψ j ((π₁.prod π₂).cast e')).V)
        (c : ℂ), v ≠ 0 → (derivB ψ j ((π₁.prod π₂).cast e')).ρ (sc n' x) v = c • v →
        ‖c‖ < nabs k x ^ ((n' : ℝ) * ((j : ℝ) - 1) / 2)
def TopProdD : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (r t : ℕ) (π₁ : GRep k r) (π₂ : GRep k t),
    IsSmooth π₁.ρ → π₁.ρ.IsIrreducible → IsUnitarisable π₁.ρ → IsSmooth π₂.ρ → π₂.ρ.IsIrreducible →
    IsUnitarisable π₂.ρ → 0 < r + t →
    ∃ (n h : ℕ) (e : r + t = n + h), 0 < h ∧ IsTopD ψ ((π₁.prod π₂).cast e) ∧
      ∃ (r' t' : ℕ) (e₂ : r' + t' = n) (σ₁ : GRep k r') (σ₂ : GRep k t') (χ : GL (Fin n) k →* ℂˣ),
        IsSmooth σ₁.ρ ∧ σ₁.ρ.IsIrreducible ∧ IsUnitarisable σ₁.ρ ∧ IsSmooth σ₂.ρ ∧ σ₂.ρ.IsIrreducible ∧
        IsUnitarisable σ₂.ρ ∧ Nonempty ((derivB ψ h ((π₁.prod π₂).cast e)).ρ.Equiv (twist ((σ₁.prod σ₂).cast e₂).ρ χ))
end PositivityTheory.RgUd.Prod


