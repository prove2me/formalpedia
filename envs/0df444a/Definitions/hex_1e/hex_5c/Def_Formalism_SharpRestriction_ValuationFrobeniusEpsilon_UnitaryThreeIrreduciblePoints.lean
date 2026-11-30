-- Prove2me | Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:35.899424+00:00
-- url     : https://prove2.me/theorems/1e5c1401-21a5-5e46-8952-2f703748ebf5
-- title:
--   Unitary Three Irreducible Points
-- statement:
--   Definitions and structural lemmas for Unitary Three Irreducible Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/UnitaryThreeIrreduciblePoints.lean

import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TV
namespace Formalism.MainNotions.V
variable {D : D7} (V : VData D)
instance numberField_of_fd (K : IntermediateField ℚ QbarQ) [FiniteDimensional ℚ K] : NumberField K := ⟨⟩
def scalarGL (R : Type) [CommRing R] (n : ℕ) : Rˣ →* GL (Fin n) R :=
  Units.map (Matrix.scalar (Fin n) : R →+* Matrix (Fin n) (Fin n) R).toMonoidHom
theorem scalarGL_commute (R : Type) [CommRing R] (n : ℕ) (u : Rˣ) (M : GL (Fin n) R) :
    Commute (scalarGL R n u) M := by
  apply Units.ext
  exact Matrix.scalar_commute (u : R) (fun r => Commute.all _ r) (M : Matrix (Fin n) (Fin n) R)
def twistRep {H R : Type} [Group H] [CommRing R] {n : ℕ} (ρ : H →* GL (Fin n) R) (χ : H →* Rˣ) :
    H →* GL (Fin n) R where
  toFun g := ρ g * scalarGL R n (χ g)
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, mul_assoc]
    congr 1
    exact (scalarGL_commute R n (χ a) (ρ b)).symm.left_comm _
def IsDirSum {H R : Type} [Group H] [CommRing R] {m k : ℕ} (ρ : H →* GL (Fin (m + k)) R)
    (ρ₁ : H →* GL (Fin m) R) (ρ₂ : H →* GL (Fin k) R) : Prop :=
  ∃ P : GL (Fin (m + k)) R, ∀ g : H,
    ((P⁻¹ * ρ g * P : GL (Fin (m + k)) R) : Matrix (Fin (m + k)) (Fin (m + k)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (ρ₁ g : Matrix (Fin m) (Fin m) R) 0 0 (ρ₂ g : Matrix (Fin k) (Fin k) R))
def charRep {H R : Type} [Group H] [CommRing R] (χ : H →* Rˣ) : H →* GL (Fin 1) R :=
  (scalarGL R 1).comp χ
def dualRep {H R : Type} [Group H] [CommRing R] {n : ℕ} (σ : H →* GL (Fin n) R) :
    H →* GL (Fin n) R where
  toFun g :=
    ⟨Matrix.transpose (((σ g)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R),
      Matrix.transpose ((σ g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R),
      by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]⟩
  map_one' := by ext1; simp
  map_mul' a b := by
    ext1
    simp only [map_mul, mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
def IsIsoRep {H R : Type} [Group H] [CommRing R] {n : ℕ} (ρ ρ' : H →* GL (Fin n) R) : Prop :=
  ∃ P : GL (Fin n) R, ∀ g : H, P⁻¹ * ρ g * P = ρ' g
def ChiConj (D : D7) (χ χ'' : Chi D) : Prop := ∃ k : ℕ, Nat.Coprime k (orderOf χ) ∧ χ'' = χ ^ k
def degQ (D : D7) (χ : Chi D) : ℕ := Nat.totient (orderOf χ)
open Classical in

def chiOrbit (D : D7) (χ : Chi D) : Finset (Chi D) := Finset.univ.filter (ChiConj D χ)
def chiKC (K : IntermediateField ℚ QbarQ) (g : GQ) : ℂˣ :=
  haveI := Classical.dec (g ∈ K.fixingSubgroup); if g ∈ K.fixingSubgroup then 1 else -1
def IsQi (K : IntermediateField ℚ QbarQ) : Prop :=
  ∃ x : QbarQ, x ^ 2 = -1 ∧ K = IntermediateField.adjoin ℚ {x}
def UnitaryCaseGaussian (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ) : Prop :=
  (∃ g ∈ V.Iq l, V.psiBar l e χ g ^ 2 ≠ 1) ∧ IsQi K
def UnitaryCaseInert (l : ℕ) [Fact l.Prime] (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    [FiniteDimensional ℚ K] : Prop :=
  (Ideal.span {((l : ℕ) : 𝓞 K)}).IsPrime ∧ V.aOf l χ = 0 ∧ ¬ l ∣ condV D
structure UnitaryThreeData (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    [FiniteDimensional ℚ K] : Prop where
  l_ne_two : l ≠ 2
  e_mem : e ∈ eRange D
  psi_even : V.PsiEven l e χ
  K_quad : Module.finrank ℚ K = 2
  K_imag : IsTotallyComplex K
  l_unram : ¬ ((l : ℤ) ∣ discr K)
  l_classNo : Nat.Coprime l (classNumber K)
  dK_coprime : IsCoprime (discr K) ((D.host.q : ℤ) * (D.host.d : ℤ))
  chiK_not : ¬ ∃ χ₀ : Chi D, ∀ g : GQ, V.chiGQ χ₀ g = chiKC K g
  sq_ne : ∃ g ∈ K.fixingSubgroup, V.psiBar l e χ g ^ 2 ≠ 1
  om_ne : ∃ g ∈ K.fixingSubgroup, V.omBar l g * V.psiBar l e χ g ≠ 1
  om_inv_ne : ∃ g ∈ K.fixingSubgroup, V.psiBar l e χ g ≠ V.omBar l g
  frame : UnitaryCaseGaussian V l e χ K ∨ UnitaryCaseInert V l χ K
def IsNormElt (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    (g1 : GQ) : Prop :=
  g1 ∈ K.fixingSubgroup ∧ V.psiBar l e χ g1 ^ 2 ≠ 1
def IsRIota3 {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ QbarQ) [FiniteDimensional ℚ K]
    (π : (V.spec K 3).Rep) (ρ : K.fixingSubgroup →* GL (Fin 3) (QbarL l)) : Prop :=
  V.IsRi π (VData.toRecRep ρ)
def AttachedGL3 {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ QbarQ) [FiniteDimensional ℚ K]
    (ρ : K.fixingSubgroup →* GL (Fin 3) (QbarL l)) : Prop :=
  ∃ π : (V.spec K 3).Rep, V.IsRACSDC K 3 π ∧ IsRIota3 V K π ρ
def UnitaryThreeFiniteness (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ) (g1 : GQ) :
    Prop :=
  Module.Finite (V.Ol l) (V.S3zero l e χ K g1)
def UnitaryThreeIrreduciblePoints (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    [FiniteDimensional ℚ K] (g1 : GQ) : Prop :=
  ∀ ξ : V.S3 l e χ K g1 →+* QbarL l, V.IsPt3 ξ → Formalism.ConjugateSelfDual.Irred (VData.toRecRep (V.rho3 ξ)) →
    AttachedGL3 V K (twistRep (V.rho3 ξ) ((epsL l).comp K.fixingSubgroup.subtype)⁻¹)
def UnitaryThreeAutomorphy : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    [FiniteDimensional ℚ K], UnitaryThreeData V l e χ K →
    ∃ g1 : GQ, IsNormElt V l e χ K g1 ∧ UnitaryThreeFiniteness V l e χ K g1 ∧ UnitaryThreeIrreduciblePoints V l e χ K g1
structure GSp4BaseConditions (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) : Prop where
  l_ne_two : l ≠ 2
  e_mem : e ∈ eRange D
  psi_even : V.PsiEven l e χ
  psibar_sq : ∀ g : GQ, V.psiBar l e χ g ^ 2 = 1
  psibar_ne : ∃ g : GQ, V.psiBar l e χ g ≠ 1
  chi_ne : χ ≠ 1
  two_le_e : 2 ≤ e
  l_coprime : Nat.Coprime l (condV D)
  two_l_lt : 2 * l < D.host.q ∧ 2 * l < D.host.d
structure GSp4Data (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (n' : ℕ)
    (ξ' : DirichletCharacter ℂ (2 ^ n')) : Prop where
  base : GSp4BaseConditions V l e χ
  n'_ge : 12 * l ^ 7 * (D.host.q * D.host.d) ≤ 2 ^ n'
  n'_least : ∀ m < n', 2 ^ m < 12 * l ^ 7 * (D.host.q * D.host.d)
  xi_odd : ξ'.Odd
  xi_cond : ξ'.conductor = 2 ^ n'
def AttachedGL4 {l : ℕ} [Fact l.Prime] (ρ : GQ →* GL (Fin 4) (QbarL l)) : Prop :=
  ∃ π : (V.spec ℚ 4).Rep, V.IsRA ℚ 4 π ∧ V.IsRi π ρ
def IsSigmaSum {l : ℕ} [Fact l.Prime] (ρ : GQ →* GL (Fin 4) (QbarL l)) (θ α : GQ →* (QbarL l)ˣ) :
    Prop :=
  ∃ σ : GQ →* GL (Fin 2) (QbarL l), Formalism.ConjugateSelfDual.Irred σ ∧
    (∀ g : GQ, ‖(σ g : Matrix (Fin 2) (Fin 2) (QbarL l)).trace - ((θ g : QbarL l) + (α g : QbarL l))‖ < 1 ∧
      ‖(σ g : Matrix (Fin 2) (Fin 2) (QbarL l)).det - (θ g : QbarL l) * (α g : QbarL l)‖ < 1) ∧
    IsDirSum (m := 2) (k := 2) ρ σ (twistRep (dualRep σ) θ)
def GSp4Automorphy : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (n' : ℕ) (ξ' : DirichletCharacter ℂ (2 ^ n')),
    GSp4Data V l e χ n' ξ' →
    Module.Finite (V.Ol l) (V.SS4inv l e χ n' ξ') ∧
    (∀ ξ : V.symplecticHeckeAlgebra l e χ n' ξ' →+* QbarL l, V.IsPt4 ξ → Formalism.ConjugateSelfDual.Irred (V.rho4 ξ) →
      AttachedGL4 V (V.rho4 ξ)) ∧
    (∀ ξ : V.symplecticHeckeAlgebra l e χ n' ξ' →+* QbarL l, V.IsPt4 ξ →
      ¬ IsSigmaSum (V.rho4 ξ) (V.thL l e χ n' ξ') (V.alL l n' ξ'))
def phiL (l : ℕ) [Fact l.Prime] (φ : DirichletCharacter ℂ l) : GQ →* (QbarL l)ˣ :=
  (toLu (V.iotaC l)).comp
    ((φ.toUnitHom).comp ((Units.map (PadicInt.toZMod : ℤ_[l] →+* ZMod l).toMonoidHom).comp (eps l)))
def onTop {n l : ℕ} [Fact l.Prime] (ρ : GQ →* GL (Fin n) (QbarL l)) : (⊤ : Subgroup GQ) →* GL (Fin n) (QbarL l) :=
  ρ.comp (⊤ : Subgroup GQ).subtype
def IsWeight2 (π : (V.spec ℚ 2).Rep) (k : ℕ) : Prop :=
  ∀ τ : ℚ →+* ℂ, (V.spec ℚ 2).wt π τ 0 - (V.spec ℚ 2).wt π τ 1 = (k : ℤ) - 1
def LevelPrimeTo (F : Type) [Field F] [NumberField F] (n : ℕ) (π : (V.spec F n).Rep) (l : ℕ) : Prop :=
  ∃ M : ℕ, (V.spec F n).level π M ∧ Nat.Coprime M l
def IsVg {l : ℕ} [Fact l.Prime] (π : (V.spec ℚ 2).Rep) (ρ : GQ →* GL (Fin 2) (QbarL l)) : Prop :=
  V.IsRi π ρ
def OrdinaryAt (π : (V.spec ℚ 2).Rep) (l : ℕ) [Fact l.Prime] : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), ((l : ℕ) : 𝓞 ℚ) ∈ v.asIdeal →
    ∃ r : QbarL l, ‖r‖ = 1 ∧ ((V.spec ℚ 2).hecke π v).eval (V.iotaC l r) = 0
def LemmaK : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (e : ℕ), 1 ≤ e →
    ∀ π : (V.spec ℚ 2).Rep, IsWeight2 V π (2 * e + 1) → LevelPrimeTo V ℚ 2 π l →
    OrdinaryAt V π l →
    ∀ Vg : GQ →* GL (Fin 2) (QbarL l), Continuous Vg → Formalism.ConjugateSelfDual.AlmostUnram Vg → Formalism.ConjugateSelfDual.Irred Vg → IsVg V π Vg →
    (∀ τ, V.HT l 2 ⊤ (V.plc l) (onTop Vg) τ = {0, 2 * (e : ℤ)}) →
    ∀ φ : DirichletCharacter ℂ l,
      Subsingleton (V.finiteCohomology l 2 ⊤ (onTop (twistRep Vg ((epsL l) ^ e * phiL V l φ))))
def IsCorner {H R : Type} [Group H] [CommRing R] (ρ : H →* GL (Fin 3) R) (ρ₂ : H →* GL (Fin 2) R) : Prop :=
  ∀ g : H,
    (((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 ∧ ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 0 = 0 ∧
      ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 ∧ ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 1 = 0) ∧
    ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 ∧
    ((ρ₂ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 0, ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 0 2;
         ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 0, ((ρ g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 2]
def LemmaWAt (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ) (g1 : GQ) : Prop :=
  ∀ ξ : V.S3 l e χ K g1 →+* QbarL l, V.IsPt3 ξ →
    ∀ ρ₂ : K.fixingSubgroup →* GL (Fin 2) (QbarL l), Formalism.ConjugateSelfDual.Irred (VData.toRecRep ρ₂) →
    IsCorner (V.rho3 ξ) ρ₂ →
    ∀ Wr : GQ →* GL (Fin 2) (QbarL l), (∀ g : K.fixingSubgroup, Wr g = ρ₂ g) →
      (((Wr V.cc : GL (Fin 2) (QbarL l)) : Matrix (Fin 2) (Fin 2) (QbarL l)) = !![-1, 0; 0, 1] ∨
        ((Wr V.cc : GL (Fin 2) (QbarL l)) : Matrix (Fin 2) (Fin 2) (QbarL l)) = !![1, 0; 0, -1]) →
    ∃ π : (V.spec ℚ 2).Rep, IsWeight2 V π (2 * e + 1) ∧ IsVg V π (twistRep Wr ((epsL l) ^ e)⁻¹)
def LemmaW : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    [FiniteDimensional ℚ K], UnitaryThreeData V l e χ K → ∀ g1 : GQ, IsNormElt V l e χ K g1 →
    LemmaWAt V l e χ K g1
def UnitaryThreeAutomorphyWeights : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (e : ℕ) (χ : Chi D) (K : IntermediateField ℚ QbarQ)
    [FiniteDimensional ℚ K], UnitaryThreeData V l e χ K →
    ∃ g1 : GQ, IsNormElt V l e χ K g1 ∧ UnitaryThreeFiniteness V l e χ K g1 ∧ UnitaryThreeIrreduciblePoints V l e χ K g1 ∧
      LemmaWAt V l e χ K g1
variable {V}
end Formalism.MainNotions.V


