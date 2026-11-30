-- Prove2me | Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:45:39.150887+00:00
-- url     : https://prove2.me/theorems/58572aeb-e14e-4e4e-90f5-e8099249985c
-- title:
--   Depth Zero Labels Of Label Laws
-- statement:
--   Definitions and structural lemmas for Depth Zero Labels Of Label Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepthZeroLabelsOfLabelLaws.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubMemMaximalIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TameLabels
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
section Tame
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {A : ValuationSubring Ω}
end Tame
section Roots
variable {g : ℕ} [Fact g.Prime]
end Roots
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW OccursOnLevelZero IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps TransferRows GalE
  LabelLaws BaseChangeRows ResidualTie)
variable (D : D7)
def DepthZeroLabels : Prop :=
  ∀ (k : Fin 2) (v : D.nd.PlG k) (L : D.naut.LP (D.naut.plGw k v)),
    (D.naut.items₂ k _ L).natDegree ≤ D.naut.lpDim L ∧
    ((D.naut.items₂ k _ L).natDegree = D.naut.lpDim L →
      ∀ s ∈ Ine (F := D.host.E) (D.nd.plOm.1 (D.naut.plGw k v)),
        s ∈ wildSet D.nd (D.nd.plOm.1 (D.naut.plGw k v)) →
        D.naut.inePol L s = (X - 1) ^ D.naut.lpDim L)
section Blocks
variable {D} {k : Fin 2} {v : D.nd.PlG k}
def Full (L : D.naut.LP (D.naut.plGw k v)) : Prop :=
  D.naut.items₂ k _ L ≠ 0 ∧ (D.naut.items₂ k _ L).natDegree = D.naut.lpDim L
def rts (L : D.naut.LP (D.naut.plGw k v)) : Multiset (Fb (D.host.g k) (D.host.g_prime k)) :=
  @Formalism.CyclotomicNorms.rootsBar _ ⟨D.host.g_prime k⟩ (D.naut.items₂ k _ L)
end Blocks
section TameClause
variable {D} {k : Fin 2} {v : D.nd.PlG k}
end TameClause
def ResidualReading (σ : D.what₂.FT) (π : D.naut.CG D.R.r) : Prop :=
  ∀ w : D.what₂.places.Pl,
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ∃ (ι : Qbar (D.what₂.places.resChar w) ≃+* ℂ)
      (red : Zbar (D.what₂.places.resChar w) →+* Formalism.CyclotomicNorms.Fbar (D.what₂.places.resChar w)),
      (∀ r, IsGaloisRepOf D π _ ι r → IsReduction D red r (D.ntypes.rbar σ w)) ∧
      ∀ k, D.what₂.places.resChar w ≠ D.host.g k → ∀ (v : D.nd.PlG k) x, x ≠ 0 →
        ∀ z : Zbar (D.what₂.places.resChar w), (z : Qbar _) = ι.symm (D.ntypes.teichC k x) →
          red z = D.ntypes.iota k v w x
def ResidualLift (σ : D.what₂.FT) (π : D.naut.CG D.R.r) : Prop :=
  ∀ w : D.what₂.places.Pl,
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ∃ (ι : Qbar (D.what₂.places.resChar w) ≃+* ℂ)
      (red : Zbar (D.what₂.places.resChar w) →+* Formalism.CyclotomicNorms.Fbar (D.what₂.places.resChar w))
      (r : GalE D →* GL (Fin D.R.r) (Qbar (D.what₂.places.resChar w))),
      IsGaloisRepOf D π _ ι r ∧ IsReduction D red r (D.ntypes.rbar σ w) ∧
      ∀ k, D.what₂.places.resChar w ≠ D.host.g k → ∀ (v : D.nd.PlG k) x, x ≠ 0 →
        ∀ z : Zbar (D.what₂.places.resChar w), (z : Qbar _) = ι.symm (D.ntypes.teichC k x) →
          red z = D.ntypes.iota k v w x
section Row
open GlobalTheory.Proof.ListFormLabels (ListFormAt)
variable {D}
end Row
def RowBaseChange : Prop :=
  ∀ σ, OnW D σ → ∃ Sig, IsBaseChange D σ Sig ∧ ∀ π, Sig = [⟨D.R.r, π, 1⟩] → ResidualReading D σ π
open GlobalTheory.Proof.ListFormLabels (ListFormAt)
variable {D}
variable (D)
def RowParameter : Prop :=
  ∀ (i : D.nd.Loc) (σ : D.what₂.FT), D.what₂.isot (D.nd.j i) σ ≠ ⊥ →
    ∃ Sig, HasParamW D.nd D.naut i σ Sig ∧ (∀ p ∈ Sig, D.naut.csd p.π) ∧
      ∀ τ, (isoInf D.nd D.naut Sig τ).Nodup ∧ ∀ z ∈ isoInf D.nd D.naut Sig τ, ∃ n : ℤ, z = (n : ℂ)
def ResidualAtRows : Prop :=
  ∀ (i : D.nd.Loc) (σ : D.what₂.FT) (π : D.naut.CG D.R.r), D.what₂.isot (D.nd.j i) σ ≠ ⊥ →
    HasParamW D.nd D.naut i σ [⟨D.R.r, π, 1⟩] → D.naut.csd π → D.naut.ralg π → ResidualReading D σ π
variable {D}
end GlobalTheory.TameLabels


