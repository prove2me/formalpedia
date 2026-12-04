-- Prove2me | Definitions.hex_22.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OnlySecondOfFormLaws
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OnlySecondOfFormLaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:49:34.873607+00:00
-- url     : https://prove2.me/theorems/2226a891-bee0-5bae-9ee2-12a3bc800e18
-- title:
--   Only Second Of Form Laws
-- statement:
--   Definitions and structural lemmas for Only Second Of Form Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/OnlySecondOfFormLaws.lean

import Mathlib
import Definitions.hex_4e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ContinuousIffCrdA
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUniqueStatement
import Definitions.hex_88.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LactMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_6c.Thm_GlobalTheory_CoreLawsCompare_exists_isCoord
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoreLawsCompare
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def DatumSign {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (Dw : Datum H) {r : ℕ} (V' : ConjugateFieldNorm.HSpace D.host.E r)
    (ε : ℤˣ) : Prop :=
  ∃ φ : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E), Function.Injective φ ∧
    LinearMap.range φ = ConjugateFieldNorm.latAt D.host.F D.host.AA V' 1 ∧
    ∀ x y, ((Dw.EF x y : ℤ) : ℚ) =
      ((ε : ℤ) : ℚ) * Algebra.trace ℚ D.host.E (-D.host.xi0 * herm V'.Gm (φ x) (φ y))
def numsOf (D : D7) : ConjugateFieldNorm.Nums D.host.E where
  k := D.R.k
  m := D.R.m
  g := D.host.g
  g_prime := D.host.g_prime
  g_ne := D.host.g_ne
  Nc := Ideal.absNorm D.host.ccK
  Nc_pos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 D.host.ccK_ne_bot)
  AA := D.host.AA
  Os := D.what₂.phiO.range
def SpaceW (T : Core D) : Prop := ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → T.V j σ = D.sp.W j
def spW (D : D7) (j : (numsOf D).J) : ConjugateFieldNorm.HSpace D.host.E D.R.r := spOf (D.sp.W j) (D.sp.W_rank j j.2.1 j.2.2)
variable {T : Core D} (hW : SpaceW T)
def psi (j : (numsOf D).J) {σ} (hσ : GoodEmb T.Q.c σ) : ConjugateFieldNorm.GA D.host.F (spW D j) ≃* GA D (T.V j σ) :=
  (exists_isCoord (T.V j σ) (hW j j.2 σ hσ) (D.sp.W_rank j j.2.1 j.2.2)).choose
def parOf (π : Fin 2 → 𝓞 D.host.E) : ConjugateFieldNorm.CorePar D.host.F (numsOf D) where
  H := T.Q.H
  l := T.Q.l
  c := T.Q.c
  Dw j := T.Q.Dw j
  Xo j := T.Q.Xo j
  U j σ := Formalism.L2.PjFree.Unf.ofPj (T.U j σ)
  V j := spW D j
  dict j σ hσ g := T.dict j σ (psi hW j hσ g)
  mu j σ hσ g := T.mu j σ (psi hW j hσ g)
  Kf j := (T.Kf j T.σ₀).comap (psi hW j T.good_σ₀).toMonoidHom
  pi := π
def GenBy (T : Core D) (π : Fin 2 → 𝓞 D.host.E) : Prop :=
  ∀ k, (T.pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = Ideal.span {T.Q.H.bar (π k)}
def RecTies : Prop :=
  T.Q.H.d = D.host.d ∧ (T.Q.H.rt : D.host.E) = D.host.sqrtMinusD ∧ T.Q.PinField ∧
    ∀ (j : (numsOf D).J) σ (hσ : GoodEmb T.Q.c σ),
      (T.Kf j σ).comap (psi hW j hσ).toMonoidHom = (T.Kf j T.σ₀).comap (psi hW j T.good_σ₀).toMonoidHom
def ArchEquiv (T : Core D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) : Prop :=
  ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧
    ∃ x0 : ∀ c, Frame ((T.U j σ).X c).Ψ D.R.r, (∀ c, x0 c ∈ ((T.U j σ).X c).dom ∧ ∃ g, T.dict j σ g = ⟨c, x0 c⟩) ∧
      ∀ g, ∀ h ∈ GinfC (T.V j σ), ∃ γ' ∈ ((T.U j σ).X (T.dict j σ g).1).Γ,
        T.dict j σ (g * h) = ⟨(T.dict j σ g).1,
          lact γ' (rmul (T.dict j σ g).2 (archMat (T.V j σ) th hr x0 h (T.dict j σ g).1))⟩
def OnlyFirst (T : Core D) : Prop :=
  ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → Continuous (T.mu j σ) ∧ ArchEquiv T j σ
def OnlySecond (π : Fin 2 → 𝓞 D.host.E) : Prop :=
  (∀ i, π i ∈ Algebra.adjoin ℤ {T.Q.H.w0} ∧ π i * T.Q.H.bar (π i) = (D.host.g i : 𝓞 D.host.E)) ∧
  ∀ j : (numsOf D).J, ((∃ ε, DatumSign (T.Q.Dw j) (spW D j) ε) → DatumSign (T.Q.Dw j) (spW D j) 1) ∧
    (∀ σ (hσ : GoodEmb T.Q.c σ), (IsUnf (T.U j σ) → (parOf hW π).PinDict j σ hσ) ∧
      ∀ g : ConjugateFieldNorm.GA D.host.F (spW D j), g.1.1.val.det = 1 → g.2.1.val.det = 1 → (parOf hW π).mu j σ hσ g = 1) ∧
    AutomorphismGroupTopologies.WeightField (parOf hW π) j ∧ AutomorphismGroupTopologies.FrameExt (parOf hW π) j ∧ AutomorphismGroupTopologies.PtOnComp (parOf hW π) j
variable (π : Fin 2 → 𝓞 D.host.E)
end GlobalTheory.CoreLawsCompare


