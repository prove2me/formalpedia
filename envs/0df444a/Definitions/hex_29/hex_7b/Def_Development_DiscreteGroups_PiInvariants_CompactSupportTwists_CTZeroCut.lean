-- Prove2me | Definitions.hex_29.hex_7b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CTZeroCut
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CTZeroCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:23:38.488632+00:00
-- url     : https://prove2.me/theorems/297b37cd-f058-52f2-871c-63d219fa29e4
-- title:
--   CTZero Cut
-- statement:
--   Definitions and structural lemmas for CTZero Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CTZeroCut.lean

import Definitions.hex_68.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_NoPiHk
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.RgJS
open GlobalTheory.LFun Formalism.UG GlobalTheory.PRep
namespace DiscreteGroups.T1.G
attribute [local instance] borelH
section Defs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def GSat (S : Finset (HeightOneSpectrum (𝓞 E))) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) (φ : Sm E n) : Prop :=
  ∀ w, w ∉ S → FixAt w φ ∧ (B w).card = n ∧ ∀ ϖ, IsUnifV E w ϖ → ∀ j ≤ n, ∀ g : GL (Fin n) (w.adicCompletion E),
    (g : Matrix (Fin n) (Fin n) (w.adicCompletion E)) = Matrix.diagonal (fun i : Fin n => if (i : ℕ) < j then ϖ else 1) →
    ∀ R, IsHk w g R → ∃ m : ℕ, ((hk w R - satEig (qV E w) n (B w) j • (1 : Module.End ℂ (Sm E n))) ^ m) φ = 0
def sclQ (w : HeightOneSpectrum (𝓞 E)) (u : ℂ) (B : Multiset ℂˣ) : Multiset ℂ :=
  B.map fun b : ℂˣ => (b : ℂ) * ((qV E w : ℕ) : ℂ) ^ u
end Defs
def PiZSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n) (z : ℂ),
  ∃ π' : CuspSub E n, ∀ᶠ w in Filter.cofinite, ∃ B : Multiset ℂˣ, (CG.mk π').HasSat w B ∧
    ∀ ϖ, IsUnifV E w ϖ → ∀ j ≤ n, ∀ g : GL (Fin n) (w.adicCompletion E),
      (g : Matrix (Fin n) (Fin n) (w.adicCompletion E)) = Matrix.diagonal (fun i : Fin n => if (i : ℕ) < j then ϖ else 1) →
      ∀ R, IsHk w g R → ∀ v ∈ piZ π z, FixAt w v → hk w R v = satEig (qV E w) n B j • v
def TwistSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ) (σ : CuspSub E m) (u : ℂ),
  ∃ σ' : CuspSub E m, ∀ᶠ w in Filter.cofinite, ∀ B : Multiset ℂˣ, (CG.mk σ).HasSat w B →
    ∃ B' : Multiset ℂˣ, (CG.mk σ').HasSat w B' ∧ B'.map (fun b : ℂˣ => (b : ℂ)) = sclQ w u B
def CuspSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (φ : Sm E n), IsCuspForm φ →
  φ ≠ 0 → ∀ S B, GSat S B φ → ∃ σ : CuspSub E n, ∀ᶠ w in Filter.cofinite, (CG.mk σ).HasSat w (B w)
def CTEig : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (φ : Sm E n), IsAutForm φ →
  ¬ IsCuspidal φ.1 → ∀ S B, GSat S B φ →
  ∃ (r s : ℕ) (ψ₁ : Sm E r) (ψ₂ : Sm E s) (S₁ : Finset (HeightOneSpectrum (𝓞 E))) (S₂ : Finset (HeightOneSpectrum (𝓞 E)))
    (B₁ B₂ : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) (u₁ u₂ : ℂ), r + s = n ∧ 0 < r ∧ 0 < s ∧
    IsAutForm ψ₁ ∧ ψ₁ ≠ 0 ∧ GSat S₁ B₁ ψ₁ ∧ IsAutForm ψ₂ ∧ ψ₂ ≠ 0 ∧ GSat S₂ B₂ ψ₂ ∧
    ∀ᶠ w in Filter.cofinite, (B w).map (fun b : ℂˣ => (b : ℂ)) = sclQ w u₁ (B₁ w) + sclQ w u₂ (B₂ w)
def Supp : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (φ : Sm E n), IsAutForm φ →
  φ ≠ 0 → ∀ S B, GSat S B φ →
  ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ) (σ : ∀ i, CuspSub E (m i)), Nonempty ι ∧ (∀ i, 1 ≤ m i) ∧
    ∀ᶠ w in Filter.cofinite, ∃ Bi : ι → Multiset ℂˣ, (∀ i, (CG.mk (σ i)).HasSat w (Bi i)) ∧ ∑ i, Bi i = B w
end DiscreteGroups.T1.G
end


