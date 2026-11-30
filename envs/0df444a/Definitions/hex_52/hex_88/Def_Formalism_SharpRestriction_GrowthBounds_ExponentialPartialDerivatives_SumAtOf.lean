-- Prove2me | Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
-- name    : Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:29:56.204475+00:00
-- url     : https://prove2.me/theorems/52880b5c-f488-52ea-a984-c115defc8e4c
-- title:
--   Sum At Of
-- statement:
--   Definitions and structural lemmas for Sum At Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/SumAtOf.lean

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
def SumAt (V : VF C) (X : RawChart C d I κ) : Prop :=
  ∀ (g : Fin 2) (H : X.CartHyp V g) (S : Sys (RawChart.cart H))
    (t : I g → MvPowerSeries (I g) C), S.IsT t →
    ∃ Φ : κ → MvPowerSeries (I g) C, (∀ i, MvPowerSeries.constantCoeff (Φ i) = 0) ∧ (∀ i, IntS V (Φ i)) ∧
      (∀ i, MvPowerSeries.subst t (Φ i) = X.expG g i) ∧
      ∀ q : JJ I g, ∃ Λ : MvPowerSeries (I g) C, IntS V Λ ∧
        MvPowerSeries.subst (X.expG g) (X.sg (X.u (1 - g) q)) =
          S.ze t q + MvPowerSeries.subst t Λ + ∑ c : I g, if X.ty g c = X.ty (1 - g) q then
            X.sg1 (X.u g c) (X.u (1 - g) q) • (MvPowerSeries.X c : MvPowerSeries (I g) C) else 0
def DerAt (V : VF C) (X : RawChart C d I κ) : Prop :=
  ∀ (g : Fin 2) (k : I (1 - g)), ∃ J : MvPowerSeries (Fin 2 × κ) C, IntS V J ∧
    dVar (⟨1 - g, k⟩ : WV I) X.hRow =
      (X.k : C) • (MvPowerSeries.subst (fun q : Fin 2 × κ => X.expPt q.1 q.2) J -
        MvPowerSeries.subst (X.expPt g) (X.sg (X.u (1 - g) k)))
def IsCvK (V : VF C) {τ : Type} (γ : κ → MvPowerSeries τ C) : Prop :=
  ∀ i, MvPowerSeries.constantCoeff (γ i) = 0 ∧ IntS V (γ i)
def AddM (V : VF C) (X : RawChart C d I κ) : Prop :=
  ∀ (τ : Type) [Finite τ] (γ γ' : κ → MvPowerSeries τ C), IsCvK V γ → IsCvK V γ' →
    ∃ γ'' : κ → MvPowerSeries τ C, IsCvK V γ'' ∧
      (∀ i, MvPowerSeries.subst γ'' (X.lg i) = MvPowerSeries.subst γ (X.lg i) + MvPowerSeries.subst γ' (X.lg i)) ∧
      ∀ v : κ → C, (∀ i, V.Ge 0 (v i)) →
        IntS V (MvPowerSeries.subst γ'' (X.sg v) - MvPowerSeries.subst γ (X.sg v) - MvPowerSeries.subst γ' (X.sg v))
end CEqGen
end Formalism.L2.FormalSeriesBounds


