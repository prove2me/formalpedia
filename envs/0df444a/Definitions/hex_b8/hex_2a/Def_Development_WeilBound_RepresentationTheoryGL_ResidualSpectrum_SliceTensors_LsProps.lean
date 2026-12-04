-- Prove2me | Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:57.154406+00:00
-- url     : https://prove2.me/theorems/b82a0ddb-1b5d-51ee-9a7e-7fd314dcc011
-- title:
--   Ls Props
-- statement:
--   Definitions and structural lemmas for Ls Props, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/LsProps.lean

import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_dd.hex_78.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LeviMaps
import Definitions.hex_db.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_IsLocCompTwistFills
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.RSHS.LS
def RestrictAtPoint : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N c : ℕ) (n : Fin c → ℕ)
  (h : ∑ i, n i = N) (π : ∀ i, CuspSub E (n i)) (w : HeightOneSpectrum (𝓞 E)) (X : Type) [AddCommGroup X]
  [Module ℂ X] (ρ : Representation ℂ (GL (Fin N) (w.adicCompletion E)) X)
  (F : PositivityTheory.RSHS.LeviInductionForms.LocMaps (indForms h π) w ρ), F.1 ≠ 0 →
    ∃ L : X →ₗ[ℂ] ((∀ i, GA E (n i)) → ℂ), (∀ v, L v ∈ tensorForms π) ∧ L ≠ 0 ∧
      ∀ (p : parab (w.adicCompletion E) (stdBlocks n h)) (v : X),
        L (ρ p v) = fun m => L v fun i => m i * finGL E (n i)
          (locGL E (n i) w (leviProj (w.adicCompletion E) (stdBlocks n h) p i))
def ExistsProj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (c : ℕ) (n : Fin c → ℕ)
  (π : ∀ i, CuspSub E (n i)) (w : HeightOneSpectrum (𝓞 E)) (τ : ∀ i, SmIrr (GL (Fin (n i)) (w.adicCompletion E))),
  (∀ i, (π i).IsLocComp w (τ i)) → ∀ t ∈ tensorForms π, t ≠ 0 →
    ∃ p : ((∀ i, GA E (n i)) → ℂ) →ₗ[ℂ] PiTensorProduct ℂ fun i => (τ i).V, p t ≠ 0 ∧
      ∀ (g : ∀ i, GL (Fin (n i)) (w.adicCompletion E)), ∀ s ∈ tensorForms π,
        p (fun m => s fun i => m i * finGL E (n i) (locGL E (n i) w (g i))) = piTensor (fun i => (τ i).ρ) g (p s)
def FrobRecip : Prop := ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (N c : ℕ) (n : Fin c → ℕ) (h : ∑ i, n i = N) (σ' : SmIrr (GL (Fin N) k)) (W : Type) [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (∀ i, GL (Fin (n i)) k) W) (ℓ : σ'.V →ₗ[ℂ] W), ℓ ≠ 0 →
    (∀ (p : parab k (stdBlocks n h)) (v : σ'.V), ℓ (σ'.ρ p v) = ρ (leviProj k (stdBlocks n h) p) (ℓ v)) →
      ∃ f : σ'.ρ.IntertwiningMap (parInd (stdBlocks n h) (twist ρ (deltaHalf k fun i => Fin (n i))⁻¹)),
        f.toLinearMap ≠ 0
def AscIndEquiv : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N a d : ℕ)
  (h : ∑ _ : Fin d, a = N) (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin a) (w.adicCompletion E)))
  (ν : Fin d → HChar E), (∀ i, (ν i).IsAbsPow (-spehExp d i + a * spehExp d i)) →
  ∀ hd : ∑ i : Fin d, (GlobalTheory.LocGL.spehFactor (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred) d i.rev).1 = N,
    Nonempty ((parInd (stdBlocks (fun _ : Fin d => a) h)
      (twist (piTensor fun i => (σ.twist (CuspSub.locDet a (ν i) w) (CuspSub.isOpen_ker_locDet (ν i) w)).ρ)
        (deltaHalf (w.adicCompletion E) fun _ : Fin d => Fin a)⁻¹)).Equiv
      (GlobalTheory.LocGL.prodIrr (fun i : Fin d => GlobalTheory.LocGL.spehFactor (GlobalTheory.LocGL.IrrGL.of σ.ρ σ.smooth σ.irred) d i.rev) hd))
end PositivityTheory.RSHS.LS
end


