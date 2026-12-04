-- Prove2me | Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:16:37.048235+00:00
-- url     : https://prove2.me/theorems/dac19fab-45b0-5a5d-81bf-c8c75865b786
-- title:
--   Is Class Sum Pairing Forms Lat
-- statement:
--   Definitions and structural lemmas for Is Class Sum Pairing Forms Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingFormsLat.lean

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e4.hex_72.Thm_Formalism_L2_DIV_pairingBInvariant_holds
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
section Herm
variable {C ι : Type} [Fintype C] [Fintype ι] (w : C → ℕ) (G : Matrix ι ι ℂ)
def wForm (a b : C → ι → ℂ) : ℂ := ∑ c, ((w c : ℕ) : ℂ)⁻¹ * (star (a c) ⬝ᵥ G *ᵥ b c)
variable {G}
end Herm
section Forms
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok)
def coordAt (v : InfinitePlace K) (φ : S.D → S.V) : S.Cl → S.ιV → ℂ :=
  fun c i => v.embedding (S.bV.repr (φ (S.outSec.rep c)) i)
def IsFormsOf (N : Submodule (𝓞 K) S.EqFun) (Λ : HLat K) (κ : Λ.V ≃ₗ[K] S.EqFun) : Prop :=
  (∀ x, x ∈ Λ.L ↔ κ x ∈ N) ∧
    ∀ v x, ((Formalism.HermitianLatticesTheory.normAt Λ.b Λ.X v x ^ 2 : ℝ) : ℂ) = S.ipAt h v (κ x : S.D → S.V) (κ x : S.D → S.V)
def gramAt (v : InfinitePlace K) : Matrix (Fin (S.hDim h)) (Fin (S.hDim h)) ℂ :=
  Matrix.of fun i j => S.ipAt h v (S.hB h i : S.D → S.V) (S.hB h j : S.D → S.V)
@[reducible] def formsLat (N : Submodule (𝓞 K) S.EqFun) : HLat K where
  V := S.EqFun
  ι := Fin (S.hDim h)
  b := S.hB h
  X v := frameOf (gramAt S h v)
  L := N
end Forms
section Int
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (w : Pl.Pl)
end Int
section Coeff
open GlobalTheory.TestLat.Compare
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
end Coeff
section Level
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (C C' : CoefPk X n (DecoSet X.E n ST SG))
  (Λ : LevFam X.E X.K n SG)
theorem chr_inv (g : Λ.grp) : Λ.inv.chr g = (Λ.chr g)⁻¹ := by
  rw [LevFam.chr_apply Λ g, ← Finset.prod_inv_distrib]
  exact LevFam.chr_apply Λ.inv g
theorem pairBK_smul {K ι : Type} [Field K] [Fintype ι] (lam : ι → DomWeight n) (a b : Kˣ) (e : b = a⁻¹)
    (x y : VV K lam) : pairBK lam ((a : K) • x) ((b : K) • y) = pairBK lam x y := by
  rw [e, map_smul, map_smul, LinearMap.smul_apply, smul_smul, Units.inv_mul, one_smul]
def clInv : (formGSD C' Λ.inv).Cl ≃ (formGSD C Λ).Cl := Equiv.refl (formGSD C Λ).Cl
end Level
section Concrete
open GlobalTheory.TestLat.Compare
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
def dualVal (SG : Finset (HeightOneSpectrum (𝓞 X.E))) : CoefPk X (R.N R.m - 1) (DecoSet X.E (R.N R.m - 1) ∅ SG) :=
  roundPk X W.sgTrue fun d => d.1.N
@[reducible] def dualGSD : GSD X.K := formGSD (dualVal W (rowSG Pr sel mu)) (rowTy Ch sel mu P)
def rowPair : BiPair (dualGSD W Ch sel mu P) (mtildeGSD W Ch sel mu P) where
  tr := MonoidHom.id (FormG (rowTy Ch sel mu P))
  p := id
  B := pairBK W.sgTrue
  hp _ _ := rfl
  inv g x y :=
    (pairBK_smul W.sgTrue _ _ (chr_inv (rowTy Ch sel mu P) g.2) _ _).trans
      (pairingBInvariant_holds X.E X.K X.Tau _ X.emb W.sgTrue (ufGL _ _ g.1) x y)
def classSum (h : (mtildeGSD W Ch sel mu P).Ok) :
    (dualGSD W Ch sel mu P).EqFun →ₗ[X.K] (mtildeGSD W Ch sel mu P).EqFun →ₗ[X.K] X.K :=
  (rowPair W Ch sel mu P).formOf h (mtildeGSD W Ch sel mu P).outSec
variable (h : (mtildeGSD W Ch sel mu P).Ok) (h' : (dualGSD W Ch sel mu P).Ok)
def IsConcrete (emb : X.K →+* ℂ) (Λ Λ' : HLat X.K) (per : Λ.V → Λ'.V → ℂ) : Prop :=
  ∃ (κ : Λ.V ≃ₗ[X.K] (dualGSD W Ch sel mu P).EqFun) (ι : Λ'.V ≃ₗ[X.K] (mtildeGSD W Ch sel mu P).EqFun),
    IsFormsOf _ h' (dualGSD W Ch sel mu P).intDel Λ κ ∧ IsFormsOf _ h (MtildeL W Ch sel mu P) Λ' ι ∧
      ∀ x z, per x z = emb (classSum W Ch sel mu P h (κ x) (ι z))
variable {W Ch sel mu P h h'}
end Concrete
section Record
open ColumnAvoidanceConditions
variable (D : D7) (EX : ErrX D) (Ch : Chars (fieldsOf D) (primesOf D EX) D.R.m)
  (sel : HeightOneSpectrum (𝓞 (fieldsOf D).F) → HeightOneSpectrum (𝓞 (fieldsOf D).E)) {S : Set ℕ}
def LayerTie (ξ : Tup (fieldsOf D).F (fieldsOf D).E (fieldsOf D).K S) {hc : D.what₂.Tau → HCParam D.R}
    {C : ColumnChain D.R D.what₂.Tau hc} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
    (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau hc C A P) (Λ' : HLat D.what₂.LL)
    (per : M.ptLat.V → Λ'.V → ℂ) : Prop :=
  ∃ (h : (mtildeGSD (wtsOf D EX) Ch sel ξ (rPsymF Ch)).Ok) (h' : (dualGSD (wtsOf D EX) Ch sel ξ (rPsymF Ch)).Ok),
    IsConcrete (wtsOf D EX) Ch sel ξ (rPsymF Ch) h h' D.what₂.embLL M.ptLat Λ' per ∧
      ∃ e : M.clsP ≃ (mtildeGSD (wtsOf D EX) Ch sel ξ (rPsymF Ch)).Cl,
        ∀ c, Nat.card (M.stabilizer₂ c) = ((mtildeGSD (wtsOf D EX) Ch sel ξ (rPsymF Ch)).toCSD h).wt (e c)
variable (tw : D.what₂.Tup → Tup (fieldsOf D).F (fieldsOf D).E (fieldsOf D).K S) (Tw : TwForms D)
  (A : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
def PeriodTie : Prop :=
  LayerTie D EX Ch sel (1 : Tup (fieldsOf D).F (fieldsOf D).E (fieldsOf D).K S) (D.fm u) (A.MtH D.what₂.mu0)
      (PeriodPairingUnitLattice.per0 D A u) ∧
    ∀ μ, DV.Used D μ → μ ≠ D.what₂.mu0 → LayerTie D EX Ch sel (tw μ) (Tw.fm u μ) (A.MtH μ) (PeriodPairingUnitLattice.perTw D Tw A u μ)
end Record
end GlobalTheory.PeriodClassSum


