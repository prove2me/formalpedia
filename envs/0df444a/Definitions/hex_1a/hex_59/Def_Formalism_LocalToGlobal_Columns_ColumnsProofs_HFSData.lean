-- Prove2me | Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
-- name    : Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:09:10.963745+00:00
-- url     : https://prove2.me/theorems/1a5973a2-27c5-50a5-8982-cc0e1fbda1ce
-- title:
--   HFSData
-- statement:
--   Definitions and structural lemmas for HFSData, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
section TupMap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {K L : Type} [Field K] [Field L]
  (ι : K →+* L)
def chrMap : Chr F E K →* Chr F E L where
  toFun ξ := (Units.map ι.toMonoidHom).comp ξ
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
theorem chrMap_apply (ξ : Chr F E K) (x : (AfE F E)ˣ) : chrMap ι ξ x = Units.map ι.toMonoidHom (ξ x) := rfl
theorem units_map_injective : Function.Injective (Units.map ι.toMonoidHom) := by
  intro a b h
  first
  | exact Units.ext (ι.injective (congrArg Units.val h))
  | (apply Units.ext; apply ι.injective; have h' := congrArg Units.val h; simpa using h')
theorem chrMap_ker (ξ : Chr F E K) : (chrMap ι ξ).ker = ξ.ker := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, chrMap_apply]
  constructor
  · intro h
    apply units_map_injective ι
    rw [h, map_one]
  · intro h
    rw [h, map_one]
theorem chrMap_injective : Function.Injective (chrMap (F := F) (E := E) ι) := by
  intro a b h
  refine MonoidHom.ext fun x => units_map_injective ι ?_
  have hx := DFunLike.congr_fun h x
  rwa [chrMap_apply, chrMap_apply] at hx
theorem chrMap_mem_tupGrp {S : Set ℕ} {ξ : Chr F E K} (h : ξ ∈ tupGrp F E K S) : chrMap ι ξ ∈ tupGrp F E L S := by
  have hk : (chrMap ι ξ).ker = ξ.ker := chrMap_ker ι ξ
  have mk : ∀ (H : Subgroup (AfE F E)ˣ) (ζ : Chr F E L), ζ ∈ kills Lˣ H ↔ H ≤ ζ.ker := fun _ _ => Iff.rfl
  have mk' : ∀ (H : Subgroup (AfE F E)ˣ) (ζ : Chr F E K), ζ ∈ kills Kˣ H ↔ H ≤ ζ.ker := fun _ _ => Iff.rfl
  have mo : ∀ ζ : Chr F E L, ζ ∈ openChr F E L ↔ ∃ N : ℕ, 0 < N ∧ congN F E N ≤ ζ.ker := fun _ => Iff.rfl
  have mo' : ∀ ζ : Chr F E K, ζ ∈ openChr F E K ↔ ∃ N : ℕ, 0 < N ∧ congN F E N ≤ ζ.ker := fun _ => Iff.rfl
  have hT : ∀ ζ : Chr F E K, IsOfFinOrder ζ → IsOfFinOrder (chrMap ι ζ) := fun ζ hζ => by
    first
    | exact hζ.map (chrMap ι)
    | exact (chrMap ι).isOfFinOrder hζ
    | exact hζ.map
  simp only [tupGrp, finChar, Subgroup.mem_inf, Subgroup.mem_iInf, mk, mk', mo, mo', CommGroup.mem_torsion, hk] at h ⊢
  first
  | exact ⟨⟨⟨⟨h.1.1.1.1, hT _ h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, hT _ h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | (have hT' := hT _ h.1.1.1.2; tauto)
def tupMap (S : Set ℕ) : Tup F E K S →* Tup F E L S :=
  ((chrMap ι).comp (tupGrp F E K S).subtype).codRestrict (tupGrp F E L S) fun x => chrMap_mem_tupGrp ι x.2
theorem tupMap_coe {S : Set ℕ} (μ : Tup F E K S) : ((tupMap ι S μ : Tup F E L S) : Chr F E L) = chrMap ι μ := rfl
theorem tupMap_injective (S : Set ℕ) : Function.Injective (tupMap (F := F) (E := E) ι S) := by
  intro a b h
  apply Subtype.ext
  apply chrMap_injective ι
  first
  | exact congrArg Subtype.val h
  | rw [← tupMap_coe, ← tupMap_coe, h]
def tupMapEmb (S : Set ℕ) : Tup F E K S ↪ Tup F E L S := ⟨tupMap ι S, tupMap_injective ι S⟩
theorem Qprime_chrMap (ξ : Chr F E K) : Qprime (chrMap ι ξ) = Qprime ξ := by
  first
  | (unfold Qprime; rw [chrMap_ker])
  | simp only [Qprime, chrMap_ker]
end TupMap
section LevMap
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)
def Lev.coefMap {κ : Type} [CommRing κ] {n : ℕ} (l : Lev κ K n) : Lev κ L n := ⟨l.H, (Units.map ι.toMonoidHom).comp l.lam⟩
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def LevFam.coefMap {SG : Finset (HeightOneSpectrum (𝓞 E))} (Λ : LevFam E K n SG) : LevFam E L n SG :=
  fun w => (Λ w).coefMap ι
def LevFam.reidx {SG SG' : Finset (HeightOneSpectrum (𝓞 E))} (h : SG = SG') (Λ : LevFam E K n SG') : LevFam E K n SG :=
  fun w => Λ ⟨w.1, h ▸ w.2⟩
end LevMap
section LevChars
variable {K L : Type} [Field K] [Field L] (ι : K →+* L) {κ : Type} [CommRing κ] {n : ℕ}
end LevChars
open Classical in
theorem hfs_dite_finite {α β : Type} (f : α → β) {A B : Set α} (h : A = B) :
    (if h : A.Finite then h.toFinset.image f else ∅) = (if h : B.Finite then h.toFinset.image f else ∅) := by
  subst h
  rfl
section Ext
variable (X : Fields) (L : Type) [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
@[reducible] def Fields.coefExt : Fields where
  F := X.F
  E := X.E
  K := L
  Tau := X.Tau
  emb τ := ι.comp (X.emb τ)
variable {X L ι}
@[reducible] def Primes.coefExt (Pr : Primes X) : Primes (X.coefExt L ι) where
  cond := Pr.cond
  g := Pr.g
  piG := Pr.piG
  Word := Pr.Word
  T := Pr.T
  piT := Pr.piT
@[reducible] def Wts.coefExt {Word : Type} {R : Ranks} (W : Wts X Word R) : Wts (X.coefExt L ι) Word R where
  row := W.row
  hc := W.hc
  tops := W.tops
@[reducible] def Chars.coefMap {Pr : Primes X} {m : ℕ} (Ch : Chars X Pr m) : Chars (X.coefExt L ι) (Pr.coefExt (L := L) (ι := ι)) m where
  psi0 w := ι.toMonoidHom.compAddChar (Ch.psi0 w)
  chi j w := (Units.map ι.toMonoidHom).comp (Ch.chi j w)
  muVal j v := Units.map ι.toMonoidHom (Ch.muVal j v)
  etaVal v := Units.map ι.toMonoidHom (Ch.etaVal v)
variable {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
variable (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
theorem QE_coefMap (ξ : Chr X.F X.E X.K) : QE (X := X.coefExt L ι) sel (chrMap ι ξ) = QE sel ξ := by
  first
  | (unfold QE; exact hfs_dite_finite sel (Qprime_chrMap ι ξ))
  | simp only [QE, Qprime_chrMap]
theorem rowSG_coefMap (μ : Tup X.F X.E X.K S) :
    rowSG (Pr.coefExt (L := L) (ι := ι)) sel (tupMap ι S μ) = rowSG Pr sel μ := by
  first
  | exact congrArg (uSG Pr.vGs) (QE_coefMap sel (μ : Chr X.F X.E X.K))
  | simp only [rowSG, uSG, tupMap_coe, QE_coefMap]
end Ext
end Formalism.L2.Col


