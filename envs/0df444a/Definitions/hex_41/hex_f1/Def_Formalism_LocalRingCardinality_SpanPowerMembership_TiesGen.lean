-- Prove2me | Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:12.973467+00:00
-- url     : https://prove2.me/theorems/41f14bda-6d0d-5eb4-848b-156c25c2aab3
-- title:
--   Ties Gen
-- statement:
--   Definitions and structural lemmas for Ties Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/TiesGen.lean

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_03.hex_30.Thm_P2M_Formalism_BasicNotions_Examples__CD_cdScaleOf_pos_c2277533c6b6
import Theorems.hex_58.hex_6f.Thm_P2M_Formalism_BasicNotions_Examples__newtypes_idempotent_zero_b2441886dc1a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.MainNotions.S
def FdegUniq (R : Ranks) (h : HCParam R) : Prop :=
  ∃ d0 : ℝ, 0 < d0 ∧ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (σ : Matrix (Fin (2 * R.rS + R.k + 1)) (Fin (2 * R.rS + R.k + 1)) ℂ → (V →L[ℂ] V)) (d : ℝ),
    IsDS (epsSH R) (lamSH R h) σ →
    IsFdeg ((CD.cdScaleOf CD.cdHaar _ (epsSH R) : ENNReal) • Formalism.REAL.muG (epsSH R)) σ d → d = d0
variable {R : Ranks} (H : Host R)
variable (hc : Tau2 R → HCParam R) (Del : ℚ) (hDel : 0 < Del)
  (hgap : ∀ (τ : Tau2 R) (l : ℕ) (h : l + 1 < R.k - 1),
    (hc τ).v ⟨l, by omega⟩ - (hc τ).v ⟨l + 1, h⟩ = 4 * Del)
  (hlet : ∀ (τ : Tau2 R) (l : ℕ) (h : l < R.k - 2),
    (hc τ).u ⟨l + 1, by omega⟩ = (hc τ).v ⟨l, by omega⟩ - 1 / 2)
  (cdS : ∀ (n : ℕ) (_ : Fin n → Bool), NNReal) (hcdS : ∀ n ε, 0 < cdS n ε)
  (dsg : Tau2 R → ℝ) (hdsg : ∀ ρ, 0 < dsg ρ) (etaF : ℝ)
variable (T : ℕ) [hT : Fact T.Prime] (Ts : ℝ) (hTs : 0 < Ts) (Gam : ℝ) (hG : 1 < Gam)
  (hw1 : Ts ≤ T) (hw2 : (T : ℝ) ≤ (1 + 1 / ((R.f : ℝ) * R.k)) * Ts)
  (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) (ht : THyp H)
  (hlev : T ∈ H.levelPrimes) (hpde : T ≠ H.pde ∧ T ≠ H.pde')
  (pz : 𝓞 H.E) (hK : (pz : H.E) ∈ H.K) (hpz : (pz : H.E) * H.conj (pz : H.E) = (T : H.E))
  (hcong : (pz - 1) ∈ Ideal.span {((H.QS * H.q * H.d * (H.g 0 * H.g 1) ^ 2 : ℕ) : 𝓞 H.E)})
  (G : LocalGap H)
abbrev normalisedGenericRecord (hu : ∀ τ, FdegUniq R (hc τ)) : D7 :=
  rankRecord H hc Del hDel hgap hlet (CD.cdScaleOf CD.cdHaar) (CD.cdScaleOf_pos _)
      (fun τ => (hu τ).choose) (fun τ => (hu τ).choose_spec.1) etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G
def d7Tw (hu : ∀ τ, FdegUniq R (hc τ))
    (C : @TwCore R H (normalisedGenericRecord H hc Del hDel hgap hlet etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G hu).what₂ (inferInstanceAs (NumberField H.E)) H.cmStar
      (normalisedGenericRecord H hc Del hDel hgap hlet etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G hu).LL0 (normalisedGenericRecord H hc Del hDel hgap hlet etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G hu).nd) : D7 :=
  withTw (normalisedGenericRecord H hc Del hDel hgap hlet etaF T Ts hTs Gam hG hw1 hw2 hg ht hlev hpde pz hK hpz hcong G hu) (TwCore.toGap _ ⟨fun i => Empty.elim i⟩
    (fun g => newtypes_idempotent_zero H _ _ ht G.tame g) C)
end Formalism.BasicNotions.Examples₂


