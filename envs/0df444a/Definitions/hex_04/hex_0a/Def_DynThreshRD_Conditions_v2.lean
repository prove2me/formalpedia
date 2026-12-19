-- Prove2me | Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
-- name    : DynThreshRD_Conditions_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T19:41:29.123771+00:00
-- url     : https://prove2.me/theorems/040a620d-6bb8-5fba-b9f5-9f425724eefc
-- title:
--   The hypotheses of Theorem 5, second version: joint second-derivative envelope and local uniform integrability
-- statement:
--   **Joint second-derivative envelope** (`JointSecondDerivEnvelope`). For some $\eta>0$, every product $g_t(s,z,a)=Q^R_{c,t}(s,z,a)\,f_t(z\mid s)$ ($R\in\{Y,A\}$, $a=0,1$, $t\le T$, every history $s$) has a second derivative in $z$ on $[c-\eta,c+\eta]$, bounded there by a measurable envelope $B_{g'',t}(s)$, and $\sum_{t=0}^T\gamma^tE_{\pi_c}[B_{g'',t}(S_t)]<\infty$. This is the envelope the proof of Lemma C.5 (p. 49) asserts for $g_t$.
--
--   **Local uniform integrability** (`LocalTailUI`, with the conditional tail second moment `tailM2`). For some $\eta>0$, every $t\le T$, almost every history $s$ and $a=0,1$,
--
--   $$\sup_{|z-c|\le\eta}E_{\pi_c}\big[(\Gamma^Y_t)^2\,1\{|\Gamma^Y_t|>b\}\mid S_t=s,Z_t=z,A_t=a\big]\to0\quad(b\to\infty).$$
--
--   This is the property the Lindeberg step of the proof of Lemma C.7 (pp. 60-61) uses. It holds when $Y$ is bounded, and when a conditional moment of order $2+\delta$ of $\Gamma^Y_t$ is bounded near $c$.
--
--   **Conditions of Theorem 5, second version.** `Thm5PopConditions_v2` is the population part of the conditions of Theorem 5 (first version) together with the joint envelope; `Thm5Conditions_v2` is the conditions of Theorem 5 (first version) together with the joint envelope and local uniform integrability.
--
--   **Formalization Note.** These two conditions are corrections of the printed assumptions: Assumption 6 bounds the second derivatives of $Q$ and $f_t$ separately and makes only $E[B_{Q'',t}B_{f'',t}]$ summable, which does not bound $Q\,\partial^2f_t/\partial z^2$; and continuity and local boundedness of $m^Y_{2,t}$ (Assumption 5) do not give uniform integrability near the cutoff. The file imports `Def_DynThreshRD_Conditions` and changes nothing in it; `Γ^Y_t` is the full future discounted outcome (`retFrom`) and conditional laws are the kernel continuations (`forcedLaw`), as in the first version.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Theorem 5, p. 9; proofs of Lemma C.5 (p. 49) and Lemma C.7 (pp. 60-61)

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The hypotheses of Theorem 5, second version (arXiv:2512.15244v2, pp. 9, 48-49, 60-61)

Two regularity conditions that the proofs of Lemma C.5 and Lemma C.7 use but Assumptions 5-6 do
not provide, and the conditions of Theorem 5 with them added.  Everything else is the first
version (`Def_DynThreshRD_Conditions`). -/

/-- The envelope the proof of Lemma C.5 (p. 49) asserts for `g_t(s, z, a) = Q^R_{c,t}(s, z, a)
f_t(z | s)`: for some `η > 0`, each `g_t(s, ·, a)` (`R ∈ {Y, A}`, `a = 0, 1`) has a second
derivative on `[c - η, c + η]` bounded by a measurable envelope `B_{g'',t}(s)` with
`∑_t γ^t E_{π_c}[B_{g'',t}(S_t)] < ∞`.

Assumption 6 bounds the second derivatives of `Q` and of `f_t` separately and only makes
`E[B_{Q'',t} B_{f'',t}]` summable, which does not bound `Q ∂²f_t/∂z²`. -/
def JointSecondDerivEnvelope (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ) :
    Prop :=
  ∃ η > 0, ∃ Bg2 : (t : ℕ) → PHist t → ℝ,
    (∀ t : ℕ, (t : ℕ∞) ≤ T → Measurable (Bg2 t) ∧
      ∀ (s : PHist t) (R : Resp) (a : Bool),
        TwiceDiffOn c η (fun z : ℝ => Q M T γ c R t s (z : EReal) a * f t s z) ∧
        ∀ z ∈ Icc (c - η) (c + η),
          |d2within c η (fun x : ℝ => Q M T γ c R t s (x : EReal) a * f t s x) z| ≤ Bg2 t s) ∧
    (∑' t : ℕ, (if (t : ℕ∞) ≤ T then ENNReal.ofReal (γ ^ t) *
        ∫⁻ ω, ENNReal.ofReal (Bg2 t (St ω t)) ∂(law M c) else 0)) < ⊤

/-- The conditional tail second moment
`E_{π_c}[(Γ^Y_t)^2 1{|Γ^Y_t| > b} | S_t = s, Z_t = z, A_t = a]`, in `[0, ∞]`. -/
def tailM2 (M : Model) (T : ℕ∞) (γ c : ℝ) (t : ℕ) (s : PHist t) (z : EReal) (a : Bool)
    (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | b < |retFrom T γ .Y t ω|}, ENNReal.ofReal (retFrom T γ .Y t ω ^ 2)
    ∂(forcedLaw M c t s z a)

/-- Local uniform integrability of the conditional second moments, the property the Lindeberg
step of the proof of Lemma C.7 (pp. 60-61) uses ("this conditional tail second moment converges
to zero"): for some `η > 0`, every `t`, almost every history `s` and `a = 0, 1`,
`sup_{|z-c| ≤ η} E_{π_c}[(Γ^Y_t)^2 1{|Γ^Y_t| > b} | S_t = s, Z_t = z, A_t = a] → 0` as `b → ∞`.

Continuity at `c` and local boundedness of `m^Y_{2,t}` (Assumption 5) do not imply it.  It holds
when `Y` is bounded, and when a conditional moment of order `2 + δ` of `Γ^Y_t` is bounded near
`c`. -/
def LocalTailUI (M : Model) (T : ℕ∞) (γ c : ℝ) : Prop :=
  ∃ η > 0, ∀ t : ℕ, (t : ℕ∞) ≤ T → ∀ᵐ ω ∂(law M c), ∀ a : Bool,
    Tendsto (fun b : ℝ => ⨆ z ∈ Icc (c - η) (c + η), tailM2 M T γ c t (St ω t) ((z : ℝ) : EReal) a b)
      atTop (𝓝 0)

/-- The population part of the conditions of Theorem 5, second version: the first version and
the joint second-derivative envelope. -/
def Thm5PopConditions_v2 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ) : Prop :=
  Thm5PopConditions M T γ c f K h Tn ∧ JointSecondDerivEnvelope M T γ c f

/-- The conditions of Theorem 5, second version: the first version, the joint second-derivative
envelope, and local uniform integrability of the conditional second moments. -/
def Thm5Conditions_v2 (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ) : Prop :=
  Thm5Conditions M T γ c f K h Tn ∧ JointSecondDerivEnvelope M T γ c f ∧ LocalTailUI M T γ c

end DynThreshRD

end


