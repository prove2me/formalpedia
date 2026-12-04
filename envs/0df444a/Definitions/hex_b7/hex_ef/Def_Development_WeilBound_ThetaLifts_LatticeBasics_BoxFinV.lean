-- Prove2me | Definitions.hex_b7.hex_ef.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinV
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinV
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:06:24.670399+00:00
-- url     : https://prove2.me/theorems/b7efd879-b919-5535-94cf-cfca119af95e
-- title:
--   Box Fin V
-- statement:
--   Definitions and structural lemmas for Box Fin V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinV.lean

import Mathlib
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {κ β : Type} [Fintype κ] [Fintype β] {m n : ℕ}
def Rel (τ : ∀ w : InfinitePlace F, EmbOver E w) (ε : InfinitePlace F → ℤˣ) (θ : InfinitePlace F → Matrix (Fin m) (Fin m) ℂ)
    (θ' : InfinitePlace F → Matrix β β ℂ) (u u' : Matrix (Fin m) β (AE F E)) : Prop :=
  ∀ w, u'.map (piInf (τ w)) = (((ε w : ℤ) : ℂ) * Complex.I) • (θ w * u.map (piInf (τ w)) * (θ' w)ᵀ)
def dd0 (p : (κ → AF F) × (κ → AF F)) (f : SInf F κ) : SInf F κ := dop (nf p.1) (linForm (nf p.2)) f
def Gs (e : Matrix (Fin m) β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F)) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    (ε : InfinitePlace F → ℤˣ) (θ : InfinitePlace F → Matrix (Fin m) (Fin m) ℂ) (θ' : InfinitePlace F → Matrix β β ℂ)
    (f : SInf F κ) : Prop :=
  ∀ u u', At (evI F) u → At (evI F) u' → Rel τ ε θ θ' u u' → dd0 (e u') f = Complex.I • dd0 (e u) f
variable {e : Matrix (Fin m) β (AE F E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F)} {τ : ∀ w : InfinitePlace F, EmbOver E w}
  {ε ε' : InfinitePlace F → ℤˣ} {θ : InfinitePlace F → Matrix (Fin m) (Fin m) ℂ} {θ' : InfinitePlace F → Matrix β β ℂ}
  {f f' : SInf F κ}
end GlobalTheory.ThK.Dbl.Box
end


