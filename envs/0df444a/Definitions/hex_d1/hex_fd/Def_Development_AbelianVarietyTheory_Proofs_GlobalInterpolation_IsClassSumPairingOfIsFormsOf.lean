-- Prove2me | Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:36.555494+00:00
-- url     : https://prove2.me/theorems/d1fd966d-955d-5f31-986e-017244ad1c87
-- title:
--   Is Class Sum Pairing Of Is Forms Of
-- statement:
--   Definitions and structural lemmas for Is Class Sum Pairing Of Is Forms Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingOfIsFormsOf.lean

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f4.hex_ed.Thm_Formalism_L2_Col_mapS_apply
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_Col_mtildeOk
import Theorems.hex_ec.hex_c7.Thm_GlobalTheory_Mem_Col2_chr_stepX
import Theorems.hex_60.hex_b4.Thm_GlobalTheory_Mem_Col2_exists_toRowG_smul
import Theorems.hex_6b.hex_c6.Thm_GlobalTheory_Mem_Col2_mtilde_rho_toRowG
import Theorems.hex_92.hex_15.Thm_GlobalTheory_Mem_Col2_toRow_smul
import Theorems.hex_d8.hex_b4.Thm_GlobalTheory_Mem_Col2_toRow_surjective
import Theorems.hex_44.hex_c0.Thm_GlobalTheory_Proof_TensorMapDescent_map_mem_VV
import Theorems.hex_ee.hex_2a.Thm_P2M_GlobalTheory_ValCmp_use__119454e6df9c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum GlobalTheory.Mem.Col2
open scoped Matrix ComplexOrder
section Step
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
def rowPt (c : (stepX Ch sel mu P).Cl) : RowPt Pr R sel mu := toRow sel mu ((stepX Ch sel mu P).rep c).1.1
def rowCl (c : (stepX Ch sel mu P).Cl) : (mtildeGSD W Ch sel mu P).Cl := (mtildeGSD W Ch sel mu P).cls (rowPt Ch sel mu P c)
theorem rowCl_surjective : Function.Surjective (rowCl W Ch sel mu P) := by
  rintro ⟨d⟩
  obtain ⟨p, rfl⟩ := toRow_surjective sel mu d
  refine ⟨(stepX Ch sel mu P).cl () (trivPt X _ _ _ _ p), ?_⟩
  obtain ⟨g, hg⟩ := (stepX Ch sel mu P).exists_mv () (trivPt X _ _ _ _ p)
  have h1 := congrArg (fun q => toRow sel mu q.1.1) hg
  refine Eq.symm (((mtildeGSD W Ch sel mu P).cls_eq_iff _ _).2 ⟨toRowG Ch sel mu P g, ?_⟩)
  exact (toRow_smul Ch sel mu P g _).symm.trans h1
variable (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
include hd in

theorem exists_step_smul (a : FormG (rowTy Ch sel mu P).inv) (p q : (stepX Ch sel mu P).D ())
    (h : a • toRow sel mu p.1.1 = toRow sel mu q.1.1) :
    ∃ g : (stepX Ch sel mu P).G (), toRowG Ch sel mu P g = a ∧ (letI := (stepX Ch sel mu P).actD (); g • p) = q := by
  obtain ⟨g, h1, h2⟩ := exists_toRowG_smul Ch sel mu P hd a _ _ h
  refine ⟨g, h1, (trivPt X _ _ _ _).symm.injective h2⟩
include hd in
theorem rowCl_injective : Function.Injective (rowCl W Ch sel mu P) := by
  rintro ⟨⟨⟩, c⟩ ⟨⟨⟩, c'⟩ h
  obtain ⟨a, ha⟩ := ((mtildeGSD W Ch sel mu P).cls_eq_iff _ _).1 h
  obtain ⟨g, -, hg⟩ := exists_step_smul Ch sel mu P hd a _ _ ha
  refine congrArg (Sigma.mk ()) ?_
  rw [← (stepX Ch sel mu P).rp_spec () c, ← (stepX Ch sel mu P).rp_spec () c']
  exact Quotient.sound ⟨g, hg⟩
def clEquiv : (stepX Ch sel mu P).Cl ≃ (mtildeGSD W Ch sel mu P).Cl :=
  Equiv.ofBijective _ ⟨rowCl_injective W Ch sel mu P hd, rowCl_surjective W Ch sel mu P⟩
def rowSec : (mtildeGSD W Ch sel mu P).Sec where
  rep c := rowPt Ch sel mu P ((clEquiv W Ch sel mu P hd).symm c)
  spec c := (clEquiv W Ch sel mu P hd).apply_symm_apply c
theorem clInv_cls {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (C C' : CoefPk X n (DecoSet X.E n ST SG))
    (Λ : LevFam X.E X.K n SG) (d : DecoSet X.E n ST SG) :
    clInv C C' Λ ((formGSD C' Λ.inv).cls d) = (formGSD C Λ).cls d := rfl
def dualEquiv : (stepX Ch sel mu P).Cl ≃ (dualGSD W Ch sel mu P).Cl := (clEquiv W Ch sel mu P hd).trans (clInv _ _ _)
def dualSec : (dualGSD W Ch sel mu P).Sec where
  rep c := rowPt Ch sel mu P ((dualEquiv W Ch sel mu P hd).symm c)
  spec c := (clInv_cls _ _ _ _).symm.trans ((dualEquiv W Ch sel mu P hd).apply_symm_apply c)
include hd in

theorem dual_rho (g : (stepX Ch sel mu P).G ()) :
    (dualGSD W Ch sel mu P).ρ (toRowG Ch sel mu P g) = (stepX Ch sel mu P).rho X.emb W.sgTrue () g := by
  have e : (stepX Ch sel mu P).chr () g = (rowTy Ch sel mu P).chr (toRowG Ch sel mu P g).2 :=
    (chr_stepX Ch sel mu P hd g).trans ((congrArg (·⁻¹) (chr_inv _ _)).trans (inv_inv _))
  exact congrArg (fun a : X.Kˣ => (a : X.K) • rhoVr X.emb W.sgTrue (ufGL _ _ g.1)) e.symm
variable (hF : ((stepX Ch sel mu P).fam X.emb W.sgTrue).Ok)
def toStep : (dualGSD W Ch sel mu P).EqFun →ₗ[X.K] (stepX Ch sel mu P).FormsK X.emb W.sgTrue hF where
  toFun φ := ⟨fun c => φ.1 (rowPt Ch sel mu P c), fun c γ => by
    have h1 := φ.2 (toRowG Ch sel mu P γ.1) (rowPt Ch sel mu P c)
    have h2 : (toRowG Ch sel mu P γ.1) • rowPt Ch sel mu P c = rowPt Ch sel mu P c :=
      (toRow_smul Ch sel mu P γ.1 _).symm.trans (congrArg (fun q => toRow sel mu q.1.1) γ.2)
    rw [dual_rho W Ch sel mu P hd] at h1
    exact h1.symm.trans (congrArg φ.1 h2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem toStep_bijective (h' : (dualGSD W Ch sel mu P).Ok) : Function.Bijective (toStep W Ch sel mu P hd hF) := by
  constructor
  · intro φ ψ h
    apply ((dualGSD W Ch sel mu P).resOf h' (dualSec W Ch sel mu P hd)).injective
    exact Subtype.ext (funext fun c => congrFun (congrArg Subtype.val h) ((dualEquiv W Ch sel mu P hd).symm c))
  · intro x
    let f : ((dualGSD W Ch sel mu P).toCSDOf h' (dualSec W Ch sel mu P hd)).Forms :=
      ⟨fun c => x.1 ((dualEquiv W Ch sel mu P hd).symm c), fun c γ => by
        obtain ⟨g, h1, h2⟩ := exists_step_smul Ch sel mu P hd γ.1 _ _ γ.2
        have h3 := x.2 ((dualEquiv W Ch sel mu P hd).symm c) ⟨g, h2⟩
        refine Eq.trans ?_ h3
        show (dualGSD W Ch sel mu P).ρ γ.1 _ = (stepX Ch sel mu P).rho X.emb W.sgTrue () g _
        rw [← dual_rho W Ch sel mu P hd, h1]
        rfl⟩
    obtain ⟨φ, hφ⟩ := ((dualGSD W Ch sel mu P).resOf h' (dualSec W Ch sel mu P hd)).surjective f
    refine ⟨φ, Subtype.ext (funext fun c => ?_)⟩
    obtain ⟨c, rfl⟩ := (dualEquiv W Ch sel mu P hd).symm.surjective c
    exact congrFun (congrArg Subtype.val hφ) c
def ofStep (h' : (dualGSD W Ch sel mu P).Ok) :
    (stepX Ch sel mu P).FormsK X.emb W.sgTrue hF ≃ₗ[X.K] (dualGSD W Ch sel mu P).EqFun :=
  (LinearEquiv.ofBijective _ (toStep_bijective W Ch sel mu P hd hF h')).symm
end Step
section Lattice
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
  (hF : ((stepX Ch sel mu P).fam X.emb W.sgTrue).Ok) (h' : (dualGSD W Ch sel mu P).Ok)
end Lattice
section Pol
variable {K : Type} [Field K] (σ : K →+* ℂ)
end Pol
section Layer
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) {I : ChainIn X.E X.K X.Tau R} (b0 : (I.S R.m).β)
  (til : ∀ b, (stepX Ch sel mu P).D b → (I.S R.m).D b0) (ext : ∀ b, (stepX Ch sel mu P).G b →* (I.S R.m).G b0)
  (tz : X.E) (H : ∀ b, Subgroup ((stepX Ch sel mu P).G b))
@[reducible] def perOn : PerIn I where
  S' := stepX Ch sel mu P
  b0 := b0
  til := til
  ext := ext
  sg := W.sgW
  tz := tz
  H := H
variable (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) (σ : X.K →+* ℂ)
include hd in

theorem row_law (z : (mtildeGSD W Ch sel mu P).EqFun) (g : (stepX Ch sel mu P).G ()) (d : (stepX Ch sel mu P).D ()) :
    MvPolynomial.map σ (z.1 (toRow sel mu (letI := (stepX Ch sel mu P).actD (); g • d : (stepX Ch sel mu P).D ()).1.1)).1 =
      (σ ((stepX Ch sel mu P).chr () g : X.K))⁻¹ • rhoP W.sgTrue (embGL (embAt σ X.emb) ((stepX Ch sel mu P).gam () g))
        (MvPolynomial.map σ (z.1 (toRow sel mu d.1.1)).1) := by
  have h1 := z.2 (toRowG Ch sel mu P g) (toRow sel mu d.1.1)
  rw [mtilde_rho_toRowG W Ch sel mu P hd] at h1
  have h2 := (congrArg z.1 (toRow_smul Ch sel mu P g d.1.1)).trans h1
  refine (congrArg (fun y : VV X.K W.sgTrue => mapS σ y.1) h2).trans ?_
  refine (LinearMap.map_smulₛₗ (mapS σ) _ (actP W.sgTrue (embGL X.emb (ufGL _ _ g.1)) (z.1 (toRow sel mu d.1.1)).1)).trans ?_
  rw [Units.val_inv_eq_inv_val, map_inv₀, mapS_apply, GlobalTheory.ValCmp.use₂]
  congr 1
def rowEmb : (mtildeGSD W Ch sel mu P).EqFun →ₛₗ[σ] (perOn W Ch sel mu P b0 til ext tz H).Mt X.emb σ where
  toFun z := ⟨fun _ d => MvPolynomial.map σ (z.1 (toRow sel mu d.1.1)).1, fun _ d =>
    ⟨GlobalTheory.Proof.TensorMapDescent.map_mem_VV σ W.sgTrue _ (z.1 (toRow sel mu d.1.1)).2, fun g _ => row_law W Ch sel mu P hd σ z g d⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add (mapS σ) _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ => LinearMap.map_smulₛₗ (mapS σ) _ _)
variable (hX : X.Ok) (hc : X.Tau → HCParam R)
  {Pl : Rows.Places X.K} (J : AtIn I) (Z : FmIn J Pl) (hI : I.Ok) (hJ : J.Ok)
  (hQ : (perOn W Ch sel mu P b0 til ext tz H).Ok) (l : J.Laws X.emb σ hc)
  (lf : FmLaws J (perOn W Ch sel mu P b0 til ext tz H) X.emb σ hc Pl hI hQ)
  (hT : (perOn W Ch sel mu P b0 til ext tz H).Over J)
section AnyLattice
variable {Λ' : HLat X.K} {ι : Λ'.V ≃ₗ[X.K] (mtildeGSD W Ch sel mu P).EqFun}
  (hι : IsFormsOf _ (mtildeOk W Ch sel mu hX P) (MtildeL W Ch sel mu P) Λ' ι)
include hι
end AnyLattice
end Layer
end GlobalTheory.PeriodOnStep


