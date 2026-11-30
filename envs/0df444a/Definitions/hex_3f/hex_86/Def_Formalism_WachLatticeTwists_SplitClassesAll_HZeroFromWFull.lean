-- Prove2me | Definitions.hex_3f.hex_86.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWFull
-- name    : Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWFull
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:09:15.452628+00:00
-- url     : https://prove2.me/theorems/3f8693e6-904a-5796-9ec1-744aece0217b
-- title:
--   HZero From WFull
-- statement:
--   Definitions and structural lemmas for HZero From WFull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/HZeroFromWFull.lean

import Definitions.hex_16.hex_4e.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_WachTwistSplitTheoremFromTorsionBound
import Definitions.hex_80.hex_2f.Def_Formalism_WachLatticeTwists_SandwichH1Classes_StatTBW
import Definitions.hex_9b.hex_45.Def_Formalism_WachLatticeTwists_SandwichH1Classes_InvariantsOfTwistedModule
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Polynomial
def StatTBWFull : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Setup ℓ) (r : ℕ) (L : Lat ℓ R.Gg r)
    (En : Set (Matrix (Fin r) (Fin r) ℤ_[ℓ])) (M0 h0 : ℕ)
    (W : HypWc ℓ R.As R.AA R.WC R.jA R.ι R.φ R.Gg R.Hs R.act r L.ρ En R.πs R.ξ M0 h0)
    (U : Finset ℤ) (A : Matrix (Fin r) (Fin r) R.AA) (Y' : Matrix (Fin r) (Fin r) R.OC),
    R.Facts r M0 h0 → R.TateX r → A.map R.ι = (R.ι (R.jA R.x)) ^ M0 • W.Xx →
    A.map R.ϑ * Y' = (ℓ : R.OC) • (1 : Matrix (Fin r) (Fin r) R.OC) →
    Y' * A.map R.ϑ = (ℓ : R.OC) • (1 : Matrix (Fin r) (Fin r) R.OC) →
    R.Tt.HTdec (VmW R L W) R.w U →
    ∀ (e d : ℕ) (D : TBData ℓ)
      (X : LLRest ℓ (e + 1) (fun k => ModuleCat.of ℤ_[ℓ] (H1 (repT R L (0 + k)))))
      (infm : ∀ k : ℕ, (Fin r → R.Tt.Om) →ₗ[ℤ_[ℓ]] H1 (repD R L W (0 + k)))
      (infX : ∀ k : ℕ, (Fin r → R.Tt.Xm) →ₗ[ℤ_[ℓ]] H1 (repD R L W (0 + k)))
      (K : XiAdicFiltrationData ℓ) (T : Twist ℓ D.HGe) (_ : D.HYL ≃ₗ[ℤ_[ℓ]] X.HK) (_ : D.HWe ≃ₗ[ℤ_[ℓ]] K.H e), d ≠ 0 →

      (∀ k : ℕ, InfPin R L W (0 + k) (infm k) (infX k) ∧
        (pieceW R L W (A.map R.ϑ) Y' (0 + k) (infm k) (infX k)).InfRes ∧
        (pieceW R L W (A.map R.ϑ) Y' (0 + k) (infm k) (infX k)).T4) →
      (X.toLL fun k => pieceW R L W (A.map R.ϑ) Y' (0 + k) (infm k) (infX k)).LES →
      (X.toLL fun k => pieceW R L W (A.map R.ϑ) Y' (0 + k) (infm k) (infX k)).T5 →
      (X.toLL fun k => pieceW R L W (A.map R.ϑ) Y' (0 + k) (infm k) (infX k)).CorRes
        (ℓ ^ (mOf ℓ R.s (M0 + h0) - R.s)) →

      K.Inputs (R.χ R.γ) e → T.InfRes 1 → T.T4 → T.T3 → (∀ x : D.HB, (ℓ : ℤ_[ℓ]) • x = 0 → x = 0) →

      ∀ (Gs : Type) [Group Gs] [TopologicalSpace Gs] [IsTopologicalGroup Gs]
        (M : Type) [AddCommGroup M] [Module ℤ_[ℓ] M] [TopologicalSpace M] [T2Space M] [ContinuousAdd M]
        [ContinuousSMul ℤ_[ℓ] M]
        (MB : Type) [AddCommGroup MB] [Module ℤ_[ℓ] MB] [TopologicalSpace MB] [ContinuousAdd MB]
        [ContinuousSMul ℤ_[ℓ] MB]
        (aM : Representation ℤ_[ℓ] Gs M) (aB : Representation ℤ_[ℓ] Gs MB) (Fj : EqMap aM aB)
        (Hs : Subgroup Gs) (γs : Gs) (lg : Gs → ℤ_[ℓ]) (ε : ℤ_[ℓ]ˣ)
        (iGe : D.HGe ≃ₗ[ℤ_[ℓ]] H1 aM) (iB : D.HB ≃ₗ[ℤ_[ℓ]] H1 aB)
        (Os : Type) [AddCommGroup Os] [Module ℤ_[ℓ] Os] (cupL : Os →ₗ[ℤ_[ℓ]] D.HB)
        (embB : Os →ₗ[ℤ_[ℓ]] MB),
      Continuous lg → (∀ g h, lg (g * h) = lg g + lg h) → (∀ h ∈ Hs, lg h = 0) →
      (∀ S : Subgroup Gs, IsClosed (S : Set Gs) → Hs ≤ S → γs ∈ S → S = ⊤) →
      lg γs = (ε : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ R.s →
      (∀ x, iB (D.bW (D.gE x)) = Fj.onH (iGe x)) →
      (∀ y, ∃ c' : Z1 aB, (∀ σ, c'.1 σ = lg σ • embB y) ∧ iB (cupL y) = H1.mk aB c') →
      (∀ x : T.Wm, ∃ c : Z1 aM, H1.mk aM c = iGe (T.infm x) ∧ (∀ g, aM g (c.1 γs) = c.1 γs) ∧
        (∀ h ∈ Hs, c.1 h = 0) ∧ ((ℓ : ℤ_[ℓ]) ^ ceilE ℓ e) • Fj.f (c.1 γs) ∈ LinearMap.range embB) →

      D.La0 = LinearMap.range cupL → RVal D R.s e cupL →

      ∀ [Module ℚ_[ℓ] D.HV] [Module ℚ_[ℓ] D.HB] [FiniteDimensional ℚ_[ℓ] D.HV]
        [FiniteDimensional ℚ_[ℓ] D.HB] (exQ : D.HV →ₗ[ℚ_[ℓ]] D.HB) (Hfs : Submodule ℚ_[ℓ] D.HV) (δ : ℕ),
      (∀ z, exQ z = D.ex z) → (∀ (t : ℤ_[ℓ]) (x : D.HB), (t : ℚ_[ℓ]) • x = t • x) →
      Submodule.span ℚ_[ℓ] (D.La0 : Set D.HB) = ⊤ →
      Module.finrank ℚ_[ℓ] D.HV = Module.finrank ℚ_[ℓ] D.HB + δ →
      (∃ Lu : Submodule ℚ_[ℓ] D.HV, Lu ≤ Hfs ∧ Lu ≤ LinearMap.ker exQ ∧ Module.finrank ℚ_[ℓ] Lu = δ) →
      (∀ z ∈ Hfs, D.cor (D.pr z) ∈ D.HfK) → (∀ x, D.cor (D.res x) = d • x) →

      D.Comm → D.LES → D.DeRham → D.tateDualityKillsH2 R.s e →
      TBFullIn D (R.χ R.γ) R.w R.s (mOf ℓ R.s (M0 + h0)) e d U
def HZeroFromWFull : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Setup ℓ) (r : ℕ) (L : Lat ℓ R.Gg r)
    (En : Set (Matrix (Fin r) (Fin r) ℤ_[ℓ])) (M0 h0 : ℕ)
    (W : HypWc ℓ R.As R.AA R.WC R.jA R.ι R.φ R.Gg R.Hs R.act r L.ρ En R.πs R.ξ M0 h0)
    (A : Matrix (Fin r) (Fin r) R.AA) (Y' : Matrix (Fin r) (Fin r) R.OC),
    R.Facts r M0 h0 → R.FactsH → A.map R.ι = (R.ι (R.jA R.x)) ^ M0 • W.Xx →
    A.map R.ϑ * Y' = (ℓ : R.OC) • (1 : Matrix (Fin r) (Fin r) R.OC) →
    Y' * A.map R.ϑ = (ℓ : R.OC) • (1 : Matrix (Fin r) (Fin r) R.OC) →
    ∀ (ρ : ℕ) (Sτ : SL R.actO ρ) (Pp : Matrix (Fin r) (Fin ρ) R.OC) (Sp : Matrix (Fin ρ) (Fin r) R.OC)
      (Cm : Matrix (Fin ρ) (Fin r) R.Tt.Om) (Bm : Matrix (Fin r) (Fin ρ) R.Tt.Om) (Uτ : Finset ℤ),
    R.TateX ρ → (∀ g, Pp.map (R.actO g) * Sτ.Mx g = (L.sl R.actO).Mx g * Pp) → Sp * Pp = 1 →
    A.map R.ϑ * Pp = Bm.map R.eOh * (Cm.map R.eOh * (A.map R.ϑ * Pp)) →
    R.Tt.HTdec (Cm * VmW R L W * Bm) R.w Uτ → 0 ∉ Uτ → Uτ.Nonempty →
    ∀ (infm : (Fin ρ → R.Tt.Om) →ₗ[ℤ_[ℓ]]
        H1 (repU R (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh) 0))
      (infX : (Fin ρ → R.Tt.Xm) →ₗ[ℤ_[ℓ]]
        H1 (repU R (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh) 0))
      (X : InvariantsRemainingGroups ℓ (ModuleCat.of ℤ_[ℓ] (H1 (repS R Sτ 0))) (ModuleCat.of ℤ_[ℓ] (inv0 R Sτ))),
    (pieceB R Sτ (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh)
      (Cm * VmW R L W * Bm) (Cm.map R.eOh * (A.map R.ϑ * Pp)) (Sp * Y' * Bm.map R.eOh) 0 infm infX).InfRes →
    (pieceB R Sτ (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh)
      (Cm * VmW R L W * Bm) (Cm.map R.eOh * (A.map R.ϑ * Pp)) (Sp * Y' * Bm.map R.eOh) 0 infm infX).T4 →
    (X.toH0 (pieceB R Sτ (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh)
      (Cm * VmW R L W * Bm) (Cm.map R.eOh * (A.map R.ϑ * Pp)) (Sp * Y' * Bm.map R.eOh) 0 infm infX)).Union →
    (X.toH0 (pieceB R Sτ (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh)
      (Cm * VmW R L W * Bm) (Cm.map R.eOh * (A.map R.ϑ * Pp)) (Sp * Y' * Bm.map R.eOh) 0 infm infX)).Flat →
    (X.toH0 (pieceB R Sτ (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh)
      (Cm * VmW R L W * Bm) (Cm.map R.eOh * (A.map R.ϑ * Pp)) (Sp * Y' * Bm.map R.eOh) 0 infm infX)).LES →
    HZeroHypotheses (X.toH0 (pieceB R Sτ (fun g => (Cm.map R.eOh).map (R.actO g) * UmW R L W g * Bm.map R.eOh)
      (Cm * VmW R L W * Bm) (Cm.map R.eOh * (A.map R.ϑ * Pp)) (Sp * Y' * Bm.map R.eOh) 0 infm infX))
      R.w (mOf ℓ R.s (M0 + h0)) Uτ
end Formalism.RepresentationBoundsCohomology.SplitClassesAll


