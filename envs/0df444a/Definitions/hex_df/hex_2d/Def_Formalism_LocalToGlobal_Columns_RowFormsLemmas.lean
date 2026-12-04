-- Prove2me | Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
-- name    : Formalism_LocalToGlobal_Columns_RowFormsLemmas
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:52:04.951145+00:00
-- url     : https://prove2.me/theorems/df2d8c5e-7e90-533c-a007-0f506b422bbe
-- title:
--   Row Forms Lemmas
-- statement:
--   Definitions and structural lemmas for Row Forms Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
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
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section OkThms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end OkThms
section Mu0
end Mu0
section Ties
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
end Ties
section Ties2
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (w : {w // w ∈ Pr.vGs})
end Ties2
section Iso
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
theorem LevFam.conj_inv_spec (a : GLG X.E n SG) (ha : ∀ w, (Λ w).NormBy (a w)) (h : ↥Λ.grp) :
    ∃ hm : a⁻¹ * h.1 * a ∈ Λ.grp, Λ.chr ⟨_, hm⟩ = Λ.chr h := by
  obtain ⟨h', e1, e2⟩ := Λ.normBy a ha h
  have e : a⁻¹ * h.1 * a = h'.1 := by rw [e1, inv_mul_cancel_right]
  refine ⟨e ▸ h'.2, ?_⟩
  rw [← e2]
  congr 1
  exact Subtype.ext e
theorem LevFam.conj_spec (a : GLG X.E n SG) (ha : ∀ w, (Λ w).NormBy (a⁻¹ w)) (h : ↥Λ.grp) :
    ∃ hm : a * h.1 * a⁻¹ ∈ Λ.grp, Λ.chr ⟨_, hm⟩ = Λ.chr h := by
  obtain ⟨hm, e⟩ := Λ.conj_inv_spec a⁻¹ ha h
  simp only [inv_inv] at hm e
  exact ⟨hm, e⟩
def conjG (a : GLG X.E n SG) (ha : ∀ w, (Λ w).NormBy (a w)) (ha' : ∀ w, (Λ w).NormBy (a⁻¹ w)) :
    FormG Λ ≃* FormG Λ where
  toFun g := (g.1, ⟨a * g.2.1 * a⁻¹, (Λ.conj_spec a ha' g.2).1⟩)
  invFun g := (g.1, ⟨a⁻¹ * g.2.1 * a, (Λ.conj_inv_spec a ha g.2).1⟩)
  left_inv g := Prod.ext rfl (Subtype.ext (by
    show a⁻¹ * (a * g.2.1 * a⁻¹) * a = g.2.1
    group))
  right_inv g := Prod.ext rfl (Subtype.ext (by
    show a * (a⁻¹ * g.2.1 * a) * a⁻¹ = g.2.1
    group))
  map_mul' g g' := Prod.ext rfl (Subtype.ext (by
    show a * (g.2.1 * g'.2.1) * a⁻¹ = (a * g.2.1 * a⁻¹) * (a * g'.2.1 * a⁻¹)
    group))
def trIso (hC : C.Eqv) (a : GLG X.E n SG) (ha : ∀ w, (Λ w).NormBy (a w)) (ha' : ∀ w, (Λ w).NormBy (a⁻¹ w)) :
    GSD.Iso (formGSD C Λ) (formGSD C Λ) where
  eG := conjG Λ a ha ha'
  eD := MulAction.toPerm (((1 : UF X.E n), a) : UF X.E n × GLG X.E n SG)
  eV := LinearEquiv.refl _ _
  smul g d := by
    show ((1 : UF X.E n), a) • (g.1, (g.2.1 : GLG X.E n SG)) • (d : DecoSet X.E n ST SG) =
      (g.1, a * g.2.1 * a⁻¹) • ((1 : UF X.E n), a) • (d : DecoSet X.E n ST SG)
    rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, inv_mul_cancel_right]
  rho g x := by
    show ((Λ.chr g.2 : X.Kˣ) : X.K) • C.rho g.1 x = ((Λ.chr ⟨a * g.2.1 * a⁻¹, _⟩ : X.Kˣ) : X.K) • C.rho g.1 x
    rw [(Λ.conj_spec a ha' g.2).2]
  pair _ _ := rfl
  nab d := by
    show C.Nab (((1 : UF X.E n), a) • (d : DecoSet X.E n ST SG)) = _
    rw [hC.nab_smul, map_one]
    rfl
  del d := by
    show C.Del (((1 : UF X.E n), a) • (d : DecoSet X.E n ST SG)) = _
    rw [hC.del_smul, map_one]
    rfl
  rat := by
    intro i j
    show C.bV.repr (C.bV j) i ∈ cmMax X.K
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  rat_symm := by
    intro i j
    show C.bV.repr (C.bV j) i ∈ cmMax X.K
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
variable {A : Type} [Group A] (ι : A →* GLG X.E n SG) (hι : ∀ a w, (Λ w).NormBy (ι a w))
include hι in
theorem normBy_inv_of (a : A) (w : SG) : (Λ w).NormBy ((ι a)⁻¹ w) := by
  rw [← map_inv]
  exact hι a⁻¹ w
end Iso
section G0Good
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end G0Good
section Split
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
open Classical in

def Lev.ev (l : Lev κ K n) (M : GL (Fin n) κ) : Kˣ := if h : M ∈ l.H then l.lam ⟨M, h⟩ else 1
theorem Lev.ev_of_mem (l : Lev κ K n) {M : GL (Fin n) κ} (h : M ∈ l.H) : l.ev M = l.lam ⟨M, h⟩ := dif_pos h
structure Lev.Split (e : GL (Fin r) κ →* GL (Fin n) κ) (lP lK : Lev κ K n) (l0 : Lev κ K r) : Prop where
  fac : ∀ M ∈ lP.H, ∃ a ∈ l0.H, ∃ k ∈ lK.H, M = e a * k ∧ lP.ev M = l0.ev a * lK.ev k
  emb : ∀ a ∈ l0.H, e a ∈ lP.H ∧ lP.ev (e a) = l0.ev a
  sub : ∀ k ∈ lK.H, k ∈ lP.H ∧ lP.ev k = lK.ev k
theorem Lev.inv_ev (l : Lev κ K n) (M : GL (Fin n) κ) : l.inv.ev M = (l.ev M)⁻¹ := by
  by_cases h : M ∈ l.H
  · rw [Lev.ev_of_mem l h, Lev.ev_of_mem l.inv (show M ∈ l.inv.H from h)]
    rfl
  · unfold Lev.ev
    rw [dif_neg h, dif_neg (show M ∉ l.inv.H from h), inv_one]
theorem Lev.Split.inv {e : GL (Fin r) κ →* GL (Fin n) κ} {lP lK : Lev κ K n} {l0 : Lev κ K r}
    (H : Lev.Split e lP lK l0) : Lev.Split e lP.inv lK.inv l0.inv where
  fac M hM := by
    obtain ⟨a, ha, k, hk, e1, e2⟩ := H.fac M hM
    exact ⟨a, ha, k, hk, e1, by rw [Lev.inv_ev, Lev.inv_ev, Lev.inv_ev, e2, mul_inv]⟩
  emb a ha := ⟨(H.emb a ha).1, by rw [Lev.inv_ev, Lev.inv_ev, (H.emb a ha).2]⟩
  sub k hk := ⟨(H.sub k hk).1, by rw [Lev.inv_ev, Lev.inv_ev, (H.sub k hk).2]⟩
end Split
section SplitFam
variable {X : Fields} {n r : ℕ}
theorem LevFam.chr_ev {SG : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG) (h : ↥Λ.grp) :
    Λ.chr h = ∏ w, (Λ w).ev (h.1 w) := by
  rw [LevFam.chr_apply]
  exact Finset.prod_congr rfl fun w _ => (Lev.ev_of_mem _ _).symm
structure LevFam.Split {SG0 SG : Finset (HeightOneSpectrum (𝓞 X.E))} (ι : GLG X.E r SG0 →* GLG X.E n SG)
    (ΛP ΛK : LevFam X.E X.K n SG) (Λ0 : LevFam X.E X.K r SG0) : Prop where
  fac : ∀ h : ↥ΛP.grp, ∃ (a : ↥Λ0.grp) (k : ↥ΛK.grp), h.1 = ι a.1 * k.1 ∧ ΛP.chr h = Λ0.chr a * ΛK.chr k
  emb : ∀ a : ↥Λ0.grp, ∃ hm : ι a.1 ∈ ΛP.grp, ΛP.chr ⟨_, hm⟩ = Λ0.chr a
  sub : ∀ k : ↥ΛK.grp, ∃ hm : k.1 ∈ ΛP.grp, ΛP.chr ⟨_, hm⟩ = ΛK.chr k
variable {SG0 Q : Finset (HeightOneSpectrum (𝓞 X.E))}
open Classical in

def inlSG (w : SG0) : uSG SG0 Q := ⟨w.1, Finset.mem_union_left _ w.2⟩
theorem LevFam.inv_chr {SG : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG) (h : ↥Λ.grp) :
    Λ.inv.chr (⟨h.1, h.2⟩ : ↥Λ.inv.grp) = (Λ.chr h)⁻¹ := by
  rw [LevFam.chr_ev, LevFam.chr_ev, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun w _ => Lev.inv_ev _ _
theorem LevFam.Split.inv {SG : Finset (HeightOneSpectrum (𝓞 X.E))} {ι : GLG X.E r SG0 →* GLG X.E n SG}
    {ΛP ΛK : LevFam X.E X.K n SG} {Λ0 : LevFam X.E X.K r SG0} (H : LevFam.Split ι ΛP ΛK Λ0) :
    LevFam.Split ι ΛP.inv ΛK.inv Λ0.inv where
  fac h := by
    obtain ⟨a, k, e1, e2⟩ := H.fac ⟨h.1, h.2⟩
    refine ⟨⟨a.1, a.2⟩, ⟨k.1, k.2⟩, e1, ?_⟩
    rw [ΛP.inv_chr ⟨h.1, h.2⟩, Λ0.inv_chr a, ΛK.inv_chr k, e2, mul_inv]
  emb a := by
    obtain ⟨hm, e⟩ := H.emb ⟨a.1, a.2⟩
    exact ⟨hm, by rw [ΛP.inv_chr ⟨_, hm⟩, Λ0.inv_chr ⟨a.1, a.2⟩, e]⟩
  sub k := by
    obtain ⟨hm, e⟩ := H.sub ⟨k.1, k.2⟩
    exact ⟨hm, by rw [ΛP.inv_chr ⟨_, hm⟩, ΛK.inv_chr ⟨k.1, k.2⟩, e]⟩
end SplitFam
section LevelP
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
end LevelP
section LevelPMt
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
end LevelPMt
end Formalism.L2.Col


