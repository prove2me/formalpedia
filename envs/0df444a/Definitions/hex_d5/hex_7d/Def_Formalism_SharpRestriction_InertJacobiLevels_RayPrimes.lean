-- Prove2me | Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
-- name    : Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:00:13.288146+00:00
-- url     : https://prove2.me/theorems/d57d66c1-71d1-5c2a-bda4-14a82c9bdaed
-- title:
--   Ray Primes
-- statement:
--   Definitions and structural lemmas for Ray Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/RayPrimes.lean

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField
def RayPrimes : Prop :=
  ∀ d M N : ℕ, d.Prime → 0 < M → ∃ (x y : ℤ) (T : ℕ), N < T ∧ T.Prime ∧
    (T : ℤ) = (1 + M * x) ^ 2 + d * (M * y) ^ 2
def TNorm {R : Ranks} (H : Host R) (T : ℕ) : Prop :=
  ∃ π : 𝓞 H.E, (π : H.E) ∈ H.K ∧ (π : H.E) * H.conj (π : H.E) = (T : H.E) ∧
    (π - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)}
structure Fits (lb : Bool) (D : D7) {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1)) (u0 : (Rt s).A)
    (T Lw β : ℕ) (Tstar Gam : ℝ) : Prop where
  host_eq : (⟨D.R, D.host⟩ : Σ R : Ranks, Host R) = ⟨Rt s, hostOf A u0 T Lw⟩
  word : ∀ u : D.what₂.Word, u = D.u₀
  letter : ∀ u l, D.s.letter u l = lb
  eta : ∀ j w, D.what₂.etaJ j w = 0
  Aj_eq : ∀ j w, D.what₂.Aj j w = 0
  T_eq : ∀ u, (D.mem u).A.T = T
  Tstar_eq : ∀ u, (D.mem u).A.Tstar = Tstar
  Gam_eq : ∀ u, (D.mem u).A.GamP = Gam
  Del_eq : (D.s.Del : ℝ) = 1
  hv : ∀ τ (i : Fin (D.R.k - 1)), (D.hc τ).v i = 24 - 4 * ((i : ℕ) : ℚ)
  hu0 : ∀ τ (h : 0 < D.R.k), (D.hc τ).u ⟨0, h⟩ = 113 / 2
  hu : ∀ u τ (i : Fin D.R.k), 1 ≤ i.1 → i.1 + 1 < D.R.k → (D.hcW u τ).u i = 55 / 2 - 4 * ((i : ℕ) : ℚ)
  hb : ∀ τ (j : Fin D.R.m), (D.hc τ).b j = β + 2 * ((s : ℚ) + 9) * ((j : ℕ) : ℚ)
  he : ∀ τ (j : Fin D.R.m), (D.hc τ).e j = β + ((s : ℚ) + 9) + 2 * ((s : ℚ) + 9) * ((j : ℕ) : ℚ)
def ToyNormPrimeProp : Prop :=
  ∃ lb : Bool, ∀ (s B : ℕ) (A : Arith B (4 * (2 * s + 15) * 9 + 1)) (u0 : (Rt s).A) (T Lw β : ℕ)
    (Tstar Gam : ℝ), T.Prime → T ≠ 31 → T ≠ 61 → TNorm (hostOf A u0 T Lw) T → 1 ≤ β →
    Tstar ≤ T → (T : ℝ) ≤ (1 + 1 / 64) * Tstar → 1 < Gam →
    ∃ D : D7, Fits lb D A u0 T Lw β Tstar Gam
def SizeDataAt : Prop :=
  ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x1 : ℝ, 1 < x1 ∧ ∀ x, x1 < x → ∃ (s B Lw β : ℕ) (Gam : ℝ), 1 ≤ β ∧ 1 < Gam ∧
    ∀ (lb : Bool) (D : D7) (A : Arith B (4 * (2 * s + 15) * 9 + 1)) (u0 : (Rt s).A) (T : ℕ) (Tstar : ℝ),
      Real.exp (x ^ eps) ≤ T → Fits lb D A u0 T Lw β Tstar Gam →
      ∃ L : SizeData₂ D, L.sc.x = x ∧ L.sc.eps = eps ∧ L.CGam = 1 ∧ L.Cc = 2 ∧ L.Ct = eps ∧ L.LaG = x ^ eps ∧
        L.supp = ∅
end Formalism.MainNotions.Inhab
end


