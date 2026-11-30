-- Prove2me | Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:25:21.08457+00:00
-- url     : https://prove2.me/theorems/6a2366bc-85b0-5622-9743-2ea5b8894a62
-- title:
--   Curve Loc
-- statement:
--   Definitions and structural lemmas for Curve Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveLoc.lean

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
namespace CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
def fr0 (k : ℕ) (F : X.Forms) (hF : emb X la N F ∈ Vw X la N (addL (wt0 D j) wL k)) : ↥(Frac0 X la w) :=
  ⟨frac X la w k (emb X la N F),
    (Algebra.subset_adjoin (frac_mem_Hfr X la w hF) : frac X la w k (emb X la N F) ∈ Frac0 X la w)⟩
def constF : B.KO →+* ↥(Frac0 X la w) :=
  (algebraMap (Kp X la N) ↥(Frac0 X la w)).comp ((algebraMap (X.Kl la) (Kp X la N)).comp (algebraMap B.KO (X.Kl la)))
theorem emb_inc_mem (i : Fin N) : emb X la N (X.inc wL (w i)) ∈ Vw X la N (addL (wt0 D j) wL 1) := by
  rw [add_zero_weight_one_eq]
  exact emb_mem_Vw X la N wL (w i)
def xw (i : Fin N) : ↥(Frac0 X la w) := fr0 X la N w 1 (X.inc wL (w i)) (emb_inc_mem X la N w i)
def polX (Pw : MvPolynomial (Fin N) B.KO) : ↥(Frac0 X la w) := MvPolynomial.eval₂ (constF X la N w) (xw X la N w) Pw
def secOf (g : Fin N → B.Cusp j wL) : Rp X la N :=
  ∑ k, (algebraMap (Op X la N) (Kp X la N) (Tv X la N (0, k))) • emb X la N (X.inc wL (g k))
section One
variable {Ω : Type} [CommRing Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
def psiZ : Ω →+* RZs X la N Ω gF w :=
  (algebraMap (RZ X la N Ω) (RZs X la N Ω gF w)).comp
    ((Algebra.TensorProduct.includeRight : (X.Kl la ⊗[B.KO] Ω) →ₐ[X.Kl la] RZ X la N Ω).toRingHom.comp
      (Algebra.TensorProduct.includeRight : Ω →ₐ[B.KO] X.Kl la ⊗[B.KO] Ω).toRingHom)
def invS : RZs X la N Ω gF w := lwZ X la N Ω gF w (w0inv X la w)
end One
section Fam
variable {ι : Type} (Ω : ι → Type) [∀ Z, CommRing (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)] (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
end Fam
section Loc
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
def CountQAt : Prop :=
  ∀ 𝔮 : Ideal ↥(Frac0 X la w), 𝔮.IsPrime → Jid X la w ≤ 𝔮 → RingHom.ker (phiZ X la N Ω gF w) ≤ 𝔮 →
    ∀ (Pw : MvPolynomial (Fin N) B.KO) {k : ℕ}, Pw.IsHomogeneous k →
      MvPolynomial.aeval (fun i => gF (X.inc wL (w i))) Pw ≠ 0 → polX X la N w Pw ∉ 𝔮
def BirAt : Prop :=
  ∀ a : Ω, ∃ (k : ℕ) (g : B.Cusp j (wsmul k wL)) (Pw : MvPolynomial (Fin N) B.KO), Pw.IsHomogeneous k ∧
    MvPolynomial.aeval (fun i => gF (X.inc wL (w i))) Pw ≠ 0 ∧
    a * MvPolynomial.aeval (fun i => gF (X.inc wL (w i))) Pw = gF (X.inc (wsmul k wL) g)
def Den (p : ↥(Frac0 X la w)) : Prop :=
  ∀ 𝔮 : Ideal ↥(Frac0 X la w), 𝔮.IsPrime → Jid X la w ≤ 𝔮 → RingHom.ker (phiZ X la N Ω gF w) ≤ 𝔮 → p ∉ 𝔮
def Good (r : RZs X la N Ω gF w) : Prop :=
  ∃ a p : ↥(Frac0 X la w), Den X la N w gF p ∧ phiZ X la N Ω gF w p * r = phiZ X la N Ω gF w a
end Loc
end CurveLoc
end Formalism.L2.Pj


