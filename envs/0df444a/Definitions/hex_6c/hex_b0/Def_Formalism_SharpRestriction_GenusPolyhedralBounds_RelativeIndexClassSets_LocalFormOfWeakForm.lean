-- Prove2me | Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:49:49.606053+00:00
-- url     : https://prove2.me/theorems/6cb01caf-e65e-5f78-8b6c-9a393c328362
-- title:
--   Local Form Of Weak Form
-- statement:
--   Definitions and structural lemmas for Local Form Of Weak Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
abbrev trivDat (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (ϖ : X.Ol la) : LocDat X ka la where
  O' := X.Ol la
  K' := X.Kl la
  V₁ := ↥(WL X ka la)
  bc := LinearMap.id
  ϖ := ϖ
  K₁ := X.Kl la
  ι := Empty
  y := Empty.elim
  ν := Empty.elim
  ep := Empty.elim
  f := Empty.elim
  R := 0
  I := 0
  N₁ := ⊥
  Z := ThW X S ka wL wF T la
  Zm := MW X ka la
  N' := MW X ka la
  n := 0
  be := 0
  th := Fin.elim0
  c := 0
  Wsec := PUnit
  AA := ⊥
  AA' := ⊥
  N₁' := ⊥
  ρ := 0
  a := 1
  a' := 1
  Rr := fun _ => X.Ol la
  Aq := fun _ => X.Ol la
  hR := fun z => z.elim
  xq := fun _ => 0
  nq := fun _ => 0
  Fq := fun _ _ => ⊥
  rq := fun _ _ => 0
  A0 := PUnit
  n1 := 0
  F1 := fun _ => ⊤
  ι1 := Empty
  deg := Empty.elim
  δ := 0
  t := Fin.elim0
  σ := fun _ => 0
  u := Empty.elim
namespace LocDat
variable {X : PJ D B P j} {ka : WeightFamilies.Wt D j} {la : HeightOneSpectrum (𝓞 B.KO)} (L : LocDat X ka la)
def InTieW (S : Scal B) (wL : WeightFamilies.Wt D j) : Prop :=
  ∀ z, ((L.ν z : ℝ) : EReal) ≤ X.depth S.sW wL la (L.y z) ∧ (∃ m : ℤ, (L.ep z : ℝ) * L.ν z = m) ∧
    1 ≤ L.ep z
def OkW (S : Scal B) (wL wF : WeightFamilies.Wt D j) (T e : ℕ) : Prop :=
  InLat X ka la S wL wF T ∧ L.InExt ∧ L.InTieW S wL ∧ L.InRes S wL wF T e ∧ L.InPts T e ∧ L.InLead
variable {L}
end LocDat
def Thm0LocalW : Prop :=
  ∀ (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (la : HeightOneSpectrum (𝓞 B.KO)) (e : ℕ),
    H1 large₂ X H S wL nus → 1 ≤ T →
    X.Theta S ka wL wF T ≤ X.Msup ka →
    (T : ℝ) * nus la ≤ (e : ℝ) →
    ∀ L : LocDat X ka la, L.OkW S wL wF T e →
    ∀ V' : Submodule (X.Kl la) (X.Vl la), V' ≤ X.locK la (X.Msup ka) →
      X.qlen la (X.loc la (X.Msup ka) ⊓ X.ofK la V')
          (X.loc la (X.Theta S ka wL wF T) ⊓ X.ofK la V') ≠ ⊤ ∧
      ((X.qlen la (X.loc la (X.Msup ka) ⊓ X.ofK la V')
          (X.loc la (X.Theta S ka wL wF T) ⊓ X.ofK la V')).toNat : ℝ) ≤
        (e : ℝ) * (finrank (X.Kl la) V' : ℝ) + L.err T (max 0 (cc D large₂ H.Cc H.Ac H.CRc wL))
def Thm0ConclW : Prop :=
  ∀ (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (β : ℝ) (r : HeightOneSpectrum (𝓞 B.KO) → ℝ),
    H1 large₂ X H S wL nus → 1 ≤ T →
    X.Theta S ka wL wF T ≤ X.Msup ka →
    (∀ la, 0 ≤ r la) → Summable (fun la => r la * X.lN la) → (∑' la, r la * X.lN la) ≤ β →
    (∀ la (e : ℕ), (T : ℝ) * nus la ≤ (e : ℝ) →
      ∃ L : LocDat X ka la, L.OkW S wL wF T e ∧
        L.err T (max 0 (cc D large₂ H.Cc H.Ac H.CRc wL)) ≤ r la) →
    Concl X S ka wL wF T nus β
end Formalism.MainNotions.Gaps.T0


