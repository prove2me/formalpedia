-- Prove2me | Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:32:22.530451+00:00
-- url     : https://prove2.me/theorems/e3003c0b-096b-5d53-ba74-93e2507130b1
-- title:
--   Der Ker
-- statement:
--   Definitions and structural lemmas for Der Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/DerKer.lean

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.BZMir.Leib
namespace PositivityTheory.RgUd.Form.U
open PositivityTheory.RgUd.Form
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def GLEq {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (m : ℕ) (h : m + 1 ≤ N)
    (s : ℝ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  ∀ g v w, B (π (blkAt k (m + 1) N h g) v) (π (blkAt k (m + 1) N h g) w) =
    ((nabs k (Matrix.GeneralLinearGroup.det g) ^ s : ℝ) : ℂ) * B v w
def DerKer {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ψ : AddChar k Circle) (π : Representation ℂ (GL (Fin N) k) V)
    (m : ℕ) : Submodule ℂ V :=
  twKer π (derUnip k N (m + 1)) (derChar k ψ N (m + 1))
def Lvl {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ψ : AddChar k Circle) (π : Representation ℂ (GL (Fin N) k) V)
    (m : ℕ) (h : m + 2 ≤ N) (s : ℝ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  IsPsd B ∧ Kills ψ π (m + 2) B ∧ MirEq π (m + 1) h s B
def UAtom : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m N : ℕ) (h : m + 2 ≤ N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (s : ℝ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ), Lvl k ψ π m h s B →
    ∃ B₀, IsAtom h π B B₀ ∧ IsPsd B₀ ∧ (∀ v, (B₀ v v).re ≤ (B v v).re) ∧ (∀ v ∈ DerKer k ψ π m, ∀ w, B₀ v w = 0) ∧
      GLEq k π m (by omega) s B₀ ∧ MirEq π (m + 1) h s B₀
def UDens : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m N : ℕ) (h : m + 2 ≤ N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (s : ℝ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ), Lvl k ψ π m h s B →
    ∀ A₀, IsLat A₀ → ∃ B', IsDens ψ h π A₀ B B' ∧ IsPsd B' ∧ Kills ψ π (m + 1) B' ∧ MirEq π m (by omega) (s + 1) B' ∧
      (∀ v, B' v v = 0 → v ∈ twKer π (derUnip k N (m + 1)) (lvlChar k ψ N (m + 1)) ⊔ LinearMap.ker B)
def USplit : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m N : ℕ) (h : m + 2 ≤ N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (s : ℝ) (B B₀ B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) A₀,
    Lvl k ψ π m h s B → IsLat A₀ → IsAtom h π B B₀ → IsDens ψ h π A₀ B B' →
    ((∀ v, B' v v = 0) → B₀ = B) ∧ ∀ c : ℂ, (∀ v w, B₀ v w = c * B v w) → (∃ v, B' v v ≠ 0) → c = 0
def ULift : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m N : ℕ) (h : m + 2 ≤ N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (s : ℝ) (B B' C : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) A₀,
    Lvl k ψ π m h s B → IsLat A₀ → IsDens ψ h π A₀ B B' → IsPsd C → Kills ψ π (m + 1) C → MirEq π m (by omega) (s + 1) C →
    (∀ v, (C v v).re ≤ (B' v v).re) →
    ∃ I, Lvl k ψ π m h s I ∧ (∀ v, (I v v).re ≤ (B v v).re) ∧ IsDens ψ h π A₀ I C ∧ IsAtom h π I 0
def UShell : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m N : ℕ) (h : m + 2 ≤ N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (s : ℝ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ), Lvl k ψ π m h s B →
    IsAtom h π B 0 → ∀ (z : kˣ) (c : ℂ) (v : V), nabs k z < 1 →
      π (scalAt k (m + 1) N (by omega) z) v - c • v ∈ DerKer k ψ π m → v ∉ DerKer k ψ π m ⊔ LinearMap.ker B →
      ‖c‖ ^ 2 < nabs k z ^ (((m : ℝ) + 1) * s)
def UEig : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (n i : ℕ) (π : GRep k (n + i)), IsSmooth π.ρ → π.ρ.IsIrreducible →
    ∀ (t : ℝ) (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin n) k) W) (ω : kˣ →* ℂˣ), Nontrivial W →
      IsSubquotient σ ((derivB ψ i π).tw t).ρ → HasCentralChar σ ω → ∀ z : kˣ,
        ∃ x : (derivB ψ i π).V, x ≠ 0 ∧ ((derivB ψ i π).tw t).ρ (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x
def UAdm : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (n i : ℕ) (π : GRep k (n + i)), IsSmooth π.ρ → π.ρ.IsIrreducible →
    IsAdmissible (derivB ψ i π).ρ
def UAsm : Prop :=
  UAtom k → UDens k → USplit k → ULift k → UShell k → UEig k → UAdm k → ThmB k → DerivTop k ∧ DerivPos k
end PositivityTheory.RgUd.Form.U


