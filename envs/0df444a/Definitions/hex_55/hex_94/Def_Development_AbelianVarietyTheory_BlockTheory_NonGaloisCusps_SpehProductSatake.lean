-- Prove2me | Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SpehProductSatake
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SpehProductSatake
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:24.389657+00:00
-- url     : https://prove2.me/theorems/55941e85-b5ce-5e77-a050-986029002bf9
-- title:
--   Speh Product Satake
-- statement:
--   Definitions and structural lemmas for Speh Product Satake, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SpehProductSatake.lean

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
namespace GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake
def infString (d : ℕ) (A : Multiset ℂ) : Multiset ℂ :=
  A.bind fun x => (Multiset.range d).map fun j : ℕ => x + (((d : ℂ) - 1) / 2 - (j : ℂ))
def satString (q d : ℕ) (B : Multiset ℂˣ) : Multiset ℂ :=
  B.bind fun β => (Multiset.range d).map fun j : ℕ => (β : ℂ) * (q : ℂ) ^ (((d : ℂ) - 1) / 2 - (j : ℂ))
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n c : ℕ}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField in

def IsSpehProductAt (π : Submodule ℂ (UA E n → ℂ)) {a : Fin c → ℕ} (P : ∀ i, CG E (a i)) (d : Fin c → ℕ)
    (h : ∑ i, a i * d i = n) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∃ (σ : ∀ i, SmIrr (GL (Fin (a i)) (w.adicCompletion E)))
    (S : ∀ i, SmIrr (GL (Fin (a i * d i)) (w.adicCompletion E))),
    (∀ i, (P i).IsLoc w (Quotient.mk _ (σ i))) ∧
    (∀ i, GlobalTheory.LocGL.IsSpeh (GlobalTheory.LocGL.IrrGL.of (σ i).ρ (σ i).smooth (σ i).irred) (d i) (S i).ρ) ∧
    IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) (locProd h w S)
def IsSatStringAt (π : Submodule ℂ (UA E n → ℂ)) {a : Fin c → ℕ} (P : ∀ i, CG E (a i)) (d : Fin c → ℕ)
    (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∃ B : Fin c → Multiset ℂˣ, (∀ i, (P i).HasSat w (B i)) ∧
    ∀ (s : w.adicCompletion E →+* w.adicCompletion E) (ϖ : w.adicCompletion E) (q : ℕ),
      (∀ x : E, s (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x)) → IsUnramInv ϖ s q →
      ∀ β : Fin (n / 2) → ℂˣ, HasSatAt π w s ϖ q β →
        ∑ i, satString (Ideal.absNorm w.asIdeal) (d i) (B i) = (GlobalTheory.LGrp.bcParam n β).map Units.val
def IsInfStringAt (π : Submodule ℂ (UA E n → ℂ)) {a : Fin c → ℕ} (P : ∀ i, CG E (a i)) (d : Fin c → ℕ)
    (τ : E →+* ℂ) : Prop :=
  ∃ A : Fin c → Multiset ℂ, (∀ i, (P i).HasInfChar τ (A i)) ∧
    ∀ lam : DomWeight n, HasWeightAt π τ lam → ∑ i, infString (d i) (A i) = infOfWeight lam
def IsSpehBaseChange (π : Submodule ℂ (UA E n → ℂ)) {a : Fin c → ℕ} (P : ∀ i, CG E (a i)) (d : Fin c → ℕ)
    (h : ∑ i, a i * d i = n) : Prop :=
  (∀ i, 1 ≤ a i) ∧ (∀ i, 1 ≤ d i) ∧
  (Function.Injective fun i => (((⟨a i, P i⟩ : Σ b, CG E b), d i) : (Σ b, CG E b) × ℕ)) ∧
  (∀ i, (P i).IsUnitary) ∧ (∀ i, (P i).IsCsd) ∧
  (∀ w, IsSplitAt w → IsSpehProductAt π P d h w) ∧
  (∀ w, ¬ IsSplitAt w → IsUnramU π w → IsSatStringAt π P d w) ∧
  ∀ τ, IsInfStringAt π P d τ
def SpehBaseChange : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ n : ℕ, 1 ≤ n → ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π →
      ∃ (c : ℕ) (a d : Fin c → ℕ) (P : ∀ i, CG E (a i)) (h : ∑ i, a i * d i = n), IsSpehBaseChange π P d h
end GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake
end


