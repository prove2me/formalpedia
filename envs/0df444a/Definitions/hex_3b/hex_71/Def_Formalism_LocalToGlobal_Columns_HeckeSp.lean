-- Prove2me | Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- name    : Formalism_LocalToGlobal_Columns_HeckeSp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:30.332645+00:00
-- url     : https://prove2.me/theorems/3b7174fa-bafc-56e7-8778-b8e55f1f2b41
-- title:
--   Hecke Sp
-- statement:
--   Definitions and structural lemmas for Hecke Sp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bd.hex_27.Thm_Formalism_L2_Col_DecoSet_smul_val
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3a.hex_52.Thm_Formalism_L2_NCov_iSup_eq_sup_filter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
section Eig
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
def eigAt (op : I → End K V) (x : I → K) : Submodule K V :=
  ⨅ i, (op i).maxGenEigenspace (x i)
def Occurs (op : I → End K V) (x : I → K) : Prop := eigAt op x ≠ ⊥
def eigSum (op : I → End K V) (C : (I → K) → Prop) : Submodule K V :=
  ⨆ (x : I → K) (_ : C x), eigAt op x
def PairComm (op : I → End K V) : Prop := ∀ i j, Commute (op i) (op j)
def SplitOver (op : I → End K V) : Prop := ∀ i, ⨆ μ, (op i).maxGenEigenspace μ = ⊤
variable {op : I → End K V}
theorem eigAt_le_eigSum {C : (I → K) → Prop} {x : I → K} (h : C x) : eigAt op x ≤ eigSum op C :=
  le_iSup₂_of_le (f := fun x (_ : C x) => eigAt op x) x h le_rfl
theorem iSupIndep_eigAt (hc : PairComm op) : iSupIndep (eigAt op) :=
  independent_iInf_maxGenEigenspace_of_forall_mapsTo op
    fun i j φ => mapsTo_maxGenEigenspace_of_comm (hc j i) φ
theorem iSup_eigAt_eq_top [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op) :
    ⨆ x, eigAt op x = ⊤ :=
  iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute op
    (fun i j _ => hc i j) hs
theorem exists_finset_occurs [FiniteDimensional K V] (hc : PairComm op) :
    ∃ F : Finset (I → K), ∀ x, Occurs op x ↔ x ∈ F := by
  have hfin := Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_eigAt hc)
  exact ⟨hfin.toFinset, fun x => (hfin.mem_toFinset).symm⟩
theorem eigSum_eq_sup {F : Finset (I → K)} (hF : ∀ x, Occurs op x ↔ x ∈ F) (C : (I → K) → Prop)
    [DecidablePred C] : eigSum op C = (F.filter C).sup (eigAt op) :=
  iSup_eq_sup_filter (eigAt op) F (fun x h => (hF x).1 h) C
theorem eigSum_congr {C C' : (I → K) → Prop} (h : ∀ x, Occurs op x → (C x ↔ C' x)) :
    eigSum op C = eigSum op C' := by
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    by_cases h0 : eigAt op x = ⊥
    · rw [h0]; exact bot_le
    · exact eigAt_le_eigSum ((h x h0).1 hx)
  · refine iSup₂_le fun x hx => ?_
    by_cases h0 : eigAt op x = ⊥
    · rw [h0]; exact bot_le
    · exact eigAt_le_eigSum ((h x h0).2 hx)
theorem eigSum_or (C C' : (I → K) → Prop) :
    eigSum op (fun x => C x ∨ C' x) = eigSum op C ⊔ eigSum op C' := by
  simp only [eigSum, iSup_or, iSup_sup_eq]
theorem eigSum_true [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op) :
    eigSum op (fun _ => True) = ⊤ := by
  simpa [eigSum] using iSup_eigAt_eq_top hc hs
theorem disjoint_eigSum [FiniteDimensional K V] (hc : PairComm op) {C C' : (I → K) → Prop}
    (h : ∀ x, C x → ¬ C' x) : Disjoint (eigSum op C) (eigSum op C') := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_occurs hc
  rw [eigSum_eq_sup hF, eigSum_eq_sup hF]
  exact ((iSupIndep_eigAt hc).supIndep' F).disjoint_sup_sup (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (Finset.disjoint_filter.2 fun x _ h1 h2 => h x h1 h2)
theorem isCompl_eigSum [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op)
    (C : (I → K) → Prop) : IsCompl (eigSum op C) (eigSum op fun x => ¬ C x) := by
  refine ⟨disjoint_eigSum hc fun x h h' => h' h, ?_⟩
  rw [codisjoint_iff, ← eigSum_or, ← eigSum_true hc hs]
  exact eigSum_congr fun x _ => ⟨fun _ => trivial, fun _ => em _⟩
def eigProj [FiniteDimensional K V] (hc : PairComm op) (hs : SplitOver op) (C : (I → K) → Prop) :
    End K V :=
  (eigSum op C).subtype ∘ₗ Submodule.projectionOnto _ _ (isCompl_eigSum hc hs C)
end Eig
section Cov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
abbrev hAlg (O : Type) {K V I : Type} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] (op : I → End K V) : Subalgebra O (End K V) :=
  Algebra.adjoin O (Set.range op)
def hGen (O : Type) {K V I : Type} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] (op : I → End K V) (i : I) : hAlg O op :=
  ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
variable {op : I → End K V}
def sysOf (ψ : hAlg O op →ₐ[O] O) : I → K := fun i => pt ψ (hGen O op i)
theorem PairComm.range (hc : PairComm op) : ∀ a ∈ Set.range op, ∀ b ∈ Set.range op, Commute a b := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact hc i j
variable [IsLocalRing O]
end Cov
section BaseChange
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
def opL (op : I → End K V) (i : I) : End L (L ⊗[K] V) := (op i).baseChange L
def eigSumOver (op : I → End K V) (C : (I → L) → Prop) : Submodule K V :=
  ((eigSum (opL L op) C).restrictScalars K).comap (TensorProduct.mk K L V 1)
def Descends (op : I → End K V) (C : (I → L) → Prop) : Prop :=
  (eigSumOver L op C).baseChange L = eigSum (opL L op) C
variable {L} {op : I → End K V}
theorem PairComm.opL (hc : PairComm op) : PairComm (opL L op) := by
  intro i j
  have h := hc i j
  unfold Commute SemiconjBy at h ⊢
  simp only [Formalism.L2.Col.opL, Module.End.mul_eq_comp, ← LinearMap.baseChange_comp] at h ⊢
  rw [h]
end BaseChange
section Basis
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V] {op : I → End K V}
end Basis
section Poly
open Polynomial
variable {L : Type} [Field L]
def heckePolyOf (n q : ℕ) (a : ℕ → L) : L[X] :=
  ∑ i ∈ Finset.range (n + 1), C ((-1) ^ i * (q : L) ^ (i * (i - 1) / 2) * a i) * X ^ i
def blockPoly (ν : L) (q t : ℕ) : L[X] :=
  ∏ c ∈ Finset.range t, (1 - C (ν * (q : L) ^ c) * X)
def gaussBin (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, i + 1 => gaussBin q n i + q ^ (i + 1) * gaussBin q n (i + 1)
variable {Pl : Type}
def heckePoly (n : ℕ) (q : Pl → ℕ) (x : Pl × ℕ → L) (P : Pl) : L[X] :=
  heckePolyOf n (q P) fun i => x (P, i)
def HasBlocks (n : ℕ) (q : Pl → ℕ) (t : ℕ) (bl : List (Pl → L)) (x : Pl × ℕ → L) : Prop :=
  ∀ P, (bl.map fun ν => blockPoly (ν P) (q P) t).prod ∣ heckePoly n q x P
structure BlockOk (t : ℕ) (bl : List (Pl → L)) : Prop where
  one_le : 1 ≤ t
  ne_nil : bl ≠ []
  ne_zero : ∀ ν ∈ bl, ∀ P, ν P ≠ 0
def firstValA {K Pl : Type} [Field K] (muV etaV : Pl → Kˣ) (q : Pl → ℕ) (r : ℕ) (P : Pl) : K :=
  ((muV P)⁻¹ : Kˣ) * (etaV P : K) * (q P : K) ^ ((r + 1) / 2)
def firstValB {K Pl : Type} [Field K] (muV : Pl → Kˣ) (q : Pl → ℕ) (r m t : ℕ) (P : Pl) : K :=
  (muV P : K) * (q P : K) ^ ((r + (m - 1) * t) / 2)
end Poly
section Block
variable {K V Pl : Type} [Field K] [AddCommGroup V] [Module K V]
def blockSum (n : ℕ) (q : Pl → ℕ) (t : ℕ) (bl : List (Pl → K)) (op : Pl × ℕ → End K V) : Submodule K V :=
  eigSum op (HasBlocks n q t bl)
def blockSumOver (L : Type) [Field L] [Algebra K L] (n : ℕ) (q : Pl → ℕ) (t : ℕ) (bl : List (Pl → K))
    (op : Pl × ℕ → End K V) : Submodule K V :=
  eigSumOver L op (HasBlocks n q t (bl.map fun ν P => algebraMap K L (ν P)))
end Block
section Example
open Polynomial
def exSys : Fin 2 → Unit × ℕ → ℚ
  | 0 => fun x => (gaussBin 2 2 x.2 : ℚ)
  | 1 => fun x => if x.2 = 0 ∨ x.2 = 2 then 1 else 0
def exOp (x : Unit × ℕ) : End ℚ (Fin 2 → ℚ) := LinearMap.pi fun j => exSys j x • LinearMap.proj j
end Example
section Nbr
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
def IsHeckeNbr (P : Ideal (𝓞 E)) (i : ℕ) (N N' : Submodule (𝓞 E) (Sp E n)) : Prop :=
  P • N' ≤ N ∧ conjIdeal (K := E) P • N ≤ N' ∧
    Nonempty ((N ⧸ (N' ⊓ N).comap N.subtype) ≃ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ conjIdeal (K := E) P))
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def DecoSet.heckeSet (P : Ideal (𝓞 E)) (i : ℕ) (d : DecoSet E n ST SG) : Set (DecoSet E n ST SG) :=
  {d' | IsHeckeNbr P i d.1.N d'.1.N ∧ d'.1.f = d.1.f ∧ d'.1.be = d.1.be}
open Classical in

def DecoSet.heckeNb (P : Ideal (𝓞 E)) (i : ℕ) (d : DecoSet E n ST SG) : Finset (DecoSet E n ST SG) :=
  if h : (d.heckeSet P i).Finite then h.toFinset else ∅
def quotMapEquiv {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (g : W ≃ₗ[R] W)
    (A B : Submodule R W) :
    (B ⧸ (A ⊓ B).comap B.subtype) ≃ₗ[R]
      ((B.map (g : W →ₗ[R] W)) ⧸ (A.map (g : W →ₗ[R] W) ⊓ B.map (g : W →ₗ[R] W)).comap
        (B.map (g : W →ₗ[R] W)).subtype) :=
  Submodule.Quotient.equiv _ _ (g.submoduleMap B) (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf,
      Subtype.exists]
    constructor
    · rintro ⟨x, hxB, ⟨hxA, _⟩, hxy⟩
      have e : g x = y := congrArg Subtype.val hxy
      exact ⟨⟨x, hxA, e⟩, hy⟩
    · rintro ⟨⟨x, hxA, hx⟩, _⟩
      obtain ⟨x', hx'B, hx'⟩ := hy
      have e : x = x' := g.injective (hx.trans hx'.symm)
      exact ⟨x, e ▸ hx'B, ⟨hxA, e ▸ hx'B⟩, Subtype.ext hx⟩)
theorem IsHeckeNbr.gmap {P : Ideal (𝓞 E)} {i : ℕ} {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : IsHeckeNbr P i N N') (g : Sp E n ≃ₗ[E] Sp E n) : IsHeckeNbr P i (gmap g N) (gmap g N') := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := h
  refine ⟨?_, ?_, ⟨(quotMapEquiv (g.restrictScalars (𝓞 E)) N' N).symm.trans e⟩⟩
  · unfold Formalism.HermitianLatticesTheory.gmap
    rw [← Submodule.map_smul'']
    exact Submodule.map_mono h1
  · unfold Formalism.HermitianLatticesTheory.gmap
    rw [← Submodule.map_smul'']
    exact Submodule.map_mono h2
end Nbr
section NbrAct
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem DecoSet.smul_mem_heckeSet {P : Ideal (𝓞 E)} {i : ℕ} (a : UF E n × GLG E n SG)
    {d e : DecoSet E n ST SG} (h : e ∈ d.heckeSet P i) : a • e ∈ (a • d).heckeSet P i := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [DecoSet.smul_val, DecoSet.smul_val]
    exact h1.gmap _
  · rw [DecoSet.smul_val, DecoSet.smul_val]
    simp only [Deco.act, h2]
  · rw [DecoSet.smul_val, DecoSet.smul_val]
    simp only [Deco.act, h3]
theorem DecoSet.smul_mem_heckeSet_iff {P : Ideal (𝓞 E)} {i : ℕ} (a : UF E n × GLG E n SG)
    {d e : DecoSet E n ST SG} : a • e ∈ (a • d).heckeSet P i ↔ e ∈ d.heckeSet P i := by
  refine ⟨fun h => ?_, DecoSet.smul_mem_heckeSet a⟩
  have := DecoSet.smul_mem_heckeSet a⁻¹ h
  rwa [inv_smul_smul, inv_smul_smul] at this
theorem DecoSet.heckeSet_smul (P : Ideal (𝓞 E)) (i : ℕ) (a : UF E n × GLG E n SG)
    (d : DecoSet E n ST SG) : (a • d).heckeSet P i = (fun e => a • e) '' d.heckeSet P i := by
  ext e
  constructor
  · intro h
    refine ⟨a⁻¹ • e, ?_, smul_inv_smul a e⟩
    rw [← DecoSet.smul_mem_heckeSet_iff a, smul_inv_smul]
    exact h
  · rintro ⟨e', h, rfl⟩
    exact DecoSet.smul_mem_heckeSet a h
theorem DecoSet.smul_mem_heckeNb_iff {P : Ideal (𝓞 E)} {i : ℕ} (a : UF E n × GLG E n SG)
    {d e : DecoSet E n ST SG} : a • e ∈ (a • d).heckeNb P i ↔ e ∈ d.heckeNb P i := by
  have hfin : ((a • d).heckeSet P i).Finite ↔ (d.heckeSet P i).Finite := by
    rw [DecoSet.heckeSet_smul]
    exact Set.finite_image_iff (MulAction.injective a).injOn
  unfold DecoSet.heckeNb
  by_cases h : (d.heckeSet P i).Finite
  · rw [dif_pos h, dif_pos (hfin.2 h), Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact DecoSet.smul_mem_heckeSet_iff a
  · rw [dif_neg h, dif_neg (fun h' => h (hfin.1 h'))]
    simp
end NbrAct
section HeckeD
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
structure DecoPts (S : GSD K) (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
    (ST SG : Finset (HeightOneSpectrum (𝓞 E))) where

  pts : S.D ≃ DecoSet E n ST SG

  hom : S.G →* UF E n × GLG E n SG
  pts_smul : ∀ (g : S.G) (d : S.D), pts (g • d) = hom g • pts d
variable {S : GSD K}
def DecoPts.nb (c : DecoPts S E n ST SG) (P : Ideal (𝓞 E)) (i : ℕ) (d : S.D) : Finset S.D :=
  ((c.pts d).heckeNb P i).map c.pts.symm.toEmbedding
theorem DecoPts.mem_nb (c : DecoPts S E n ST SG) (P : Ideal (𝓞 E)) (i : ℕ) (d e : S.D) :
    e ∈ c.nb P i d ↔ c.pts e ∈ (c.pts d).heckeNb P i := by
  unfold DecoPts.nb
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
def heckeD (c : DecoPts S E n ST SG) (P : Ideal (𝓞 E)) (i : ℕ) : LocOp S S :=
  LocOp.ofNbr (MonoidHom.id S.G) (c.nb P i) LinearMap.id
    (by
      intro g d' d
      rw [c.mem_nb, c.mem_nb, MonoidHom.id_apply, c.pts_smul, c.pts_smul]
      exact DecoSet.smul_mem_heckeNb_iff (c.hom g))
    (by intro g x; rfl)
def SplitOff (S0 : Set (HeightOneSpectrum (𝓞 E))) : Type :=
  {P : HeightOneSpectrum (𝓞 E) // conjIdeal (K := E) P.asIdeal ≠ P.asIdeal ∧ P ∉ S0 ∧
    ∀ Q ∈ S0, Q.asIdeal ≠ conjIdeal (K := E) P.asIdeal}
def SplitOff.q {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : SplitOff S0) : ℕ := Nat.card (𝓞 E ⧸ P.1.asIdeal)
abbrev LevOff (ST SG : Finset (HeightOneSpectrum (𝓞 E))) (S0 : Set (HeightOneSpectrum (𝓞 E))) : Type :=
  SplitOff (S0 ∪ (↑ST : Set (HeightOneSpectrum (𝓞 E))) ∪ (↑SG : Set (HeightOneSpectrum (𝓞 E))))
def heckeFam (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) :
    LevOff ST SG S0 × ℕ → End K S.EqFun := fun x => (heckeD c x.1.1.asIdeal x.2).op
def heckeAlgC (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) : Subalgebra K (End K S.EqFun) :=
  hAlg K (heckeFam c S0)
def blockSumC (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) (t : ℕ)
    (bl : List (LevOff ST SG S0 → K)) (_hb : BlockOk t bl) : Submodule K S.EqFun :=
  blockSum n SplitOff.q t bl (heckeFam c S0)
def blockSumCOver (L : Type) [Field L] [Algebra K L] (c : DecoPts S E n ST SG)
    (S0 : Set (HeightOneSpectrum (𝓞 E))) (t : ℕ) (bl : List (LevOff ST SG S0 → K)) (_hb : BlockOk t bl) :
    Submodule K S.EqFun :=
  blockSumOver L n SplitOff.q t bl (heckeFam c S0)
end HeckeD
section NbrLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Pointwise
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end NbrLemmas
section Exist
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem intAt_of_mem_stdLat (Q : HeightOneSpectrum (𝓞 E)) {x : Sp E n} (hx : x ∈ stdLat E n) (j : Fin n) :
    IntAt Q (x j) := by
  obtain ⟨r, hr⟩ := (mem_stdLat x).1 hx j
  rw [← hr]
  exact IntAt.coe Q r
def redMap (Q : HeightOneSpectrum (𝓞 E)) {n i : ℕ} (h : i ≤ n) :
    stdLat E n →ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ Q.asIdeal) where
  toFun x k := redP Q (x.1 (Fin.castLE h k))
  map_add' x y := funext fun k =>
    reduction_add (intAt_of_mem_stdLat Q x.2 _) (intAt_of_mem_stdLat Q y.2 _)
  map_smul' c x := funext fun k => by
    change redP Q (c • x.1 (Fin.castLE h k)) = c • redP Q (x.1 (Fin.castLE h k))
    rw [redP_osmul c (intAt_of_mem_stdLat Q x.2 _), Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
end Exist
section Fam
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
def HeckeComm (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  PairComm (heckeFam c S0)
def HeckeFieldsIn (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  SplitOver (heckeFam c S0)
def blockProjC [FiniteDimensional K S.EqFun] (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E)))
    (hc : HeckeComm c S0) (hs : HeckeFieldsIn c S0) (t : ℕ) (bl : List (LevOff ST SG S0 → K))
    (_hb : BlockOk t bl) : End K S.EqFun :=
  eigProj hc hs (HasBlocks n SplitOff.q t bl)
end Fam
section Triv
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K]
variable (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
  (ST SG : Finset (HeightOneSpectrum (𝓞 E)))
def trivPts : DecoPts (GSD.triv K (UF E n × GLG E n SG) (DecoSet E n ST SG)) E n ST SG where
  pts := Equiv.refl _
  hom := MonoidHom.id _
  pts_smul := fun _ _ => rfl
end Triv
section NonZero
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end NonZero
end Formalism.L2.Col


