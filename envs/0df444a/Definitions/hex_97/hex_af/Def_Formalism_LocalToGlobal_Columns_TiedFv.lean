-- Prove2me | Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
-- name    : Formalism_LocalToGlobal_Columns_TiedFv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T06:50:24.860291+00:00
-- url     : https://prove2.me/theorems/97af12f6-49e5-5523-b360-a7d78ad558f0
-- title:
--   Tied Fv
-- statement:
--   Definitions and structural lemmas for Tied Fv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_f1.hex_d8.Thm_Formalism_L2_Col_rll_psi_ker
import Theorems.hex_7f.hex_2e.Thm_Formalism_L2_Col_rll_psi_surj
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_tieEV_over
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
variable (h : BasePi ST π)
def fvPsiEquiv {P : Pl E} (hP : P ∈ ST) (hov : IsOver v P) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P) :
    fMod hc n ST v ≃+ kP P :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext x
    rw [AddMonoidHom.mem_ker, rll_psi_ker hc n v h hP huniq]
    rfl : ((Formalism.UG.latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseKer E n ST)).comap
      (baseDualV hc n ST v).subtype).toAddSubgroup = (rll_psi hc n v h P).ker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (rll_psi_surj hc n v h hov))
def fvMulEquiv {R : Type} [CommRing R] (a b : R) (hab : a * b = 1) : R ≃+ R where
  toFun x := a * x
  invFun x := b * x
  left_inv x := by
    show b * (a * x) = x
    rw [← mul_assoc, mul_comm b a, hab, one_mul]
  right_inv x := by
    show a * (b * x) = x
    rw [← mul_assoc, hab, one_mul]
  map_add' := mul_add _
def fvMeL {P : Pl E} (hP : P ∈ ST) (hov : IsOver v P) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P)
    (a b : 𝓞 E ⧸ P.asIdeal) (hab : a * b = 1) : fMod hc n ST v ≃+ (𝓞 E ⧸ P.asIdeal) :=
  (fvPsiEquiv hc n v h hP hov huniq).trans (fvMulEquiv a b hab)
variable (SG : Finset (Pl E)) (c₀ : DiaG E ST)
end Loc
section Dec
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
theorem fv_unit (P : Pr.vT u) :
    (c₀ P).1 * Ideal.Quotient.mk P.1.asIdeal (tieInv hPr u P) *
      (Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)) * (c₀ P).inv) = 1 := by
  have h1 : Ideal.Quotient.mk P.1.asIdeal (tieInv hPr u P) * Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)) = 1 := by
    rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk P.1.asIdeal), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (tieInv_spec hPr u P)
  rw [mul_assoc, ← mul_assoc (Ideal.Quotient.mk P.1.asIdeal (tieInv hPr u P)), h1, one_mul]
  exact (c₀ P).val_inv
def fvMe (P : Pr.vT u) : fMod hc n (Pr.vT u) (tieEV hc hX hPr u P).1 ≃+ (𝓞 X.E ⧸ P.1.asIdeal) :=
  fvMeL hc n (tieEV hc hX hPr u P).1 (basePi_of_ok hX hPr u) P.2 (tieEV_over hc hX hPr u P)
    ((basePi_of_ok hX hPr u).over_unique hc P.2 (tieEV_over hc hX hPr u P)) _ _ (fv_unit hPr u c₀ P)
variable (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
  (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
def tieFMe (P : Pr.vT u) :
    (clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.fM (tieEV hc hX hPr u P).1 (tieEV hc hX hPr u P).2 ≃+ (𝓞 X.E ⧸ P.1.asIdeal) := by
  obtain ⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Q
  exact fvMe hc hX hPr u c₀ P
end Dec
section Rec
variable {d : ColDat} (a : ColArgs d)
def formModuleEquivAtPlace (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ) (hi : i ≤ d.R.m)
    (v : ((d.colRec a).mem u).A.vT) :
    (classAgreement a hS hH hP u i hi).lev.fM ((atTTied a hH u).eV v).1 ((atTTied a hH u).eV v).2 ≃+ ((d.colRec a).mem u).A.Fv v :=
  tieFMe d.sp.cm d.hX d.hPr d.σ₀ u (d.lev i) (colDia (X := d.X) (Pr := d.Pr) d.R u i) (d.repr u i) (hP u i)
    (fun c => (stepGSD (Pr := d.Pr) d.W d.lev u i).outSec.spec c) (stepCrd a hS hH u i hi) v
end Rec
end Formalism.L2.Col


