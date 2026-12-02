-- Prove2me | Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:04:39.111015+00:00
-- url     : https://prove2.me/theorems/8bf585dd-7dc3-5ffa-844a-beb529cdb886
-- title:
--   Et Arch Pf
-- statement:
--   Definitions and structural lemmas for Et Arch Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/EtArchPf.lean

import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Torus
open ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def thRat (X : PT E) (s : (Fin 1 → Vsp X.dim) → ℂ) (a : Fin X.r → Vsp X.dim) : ℝ :=
  ∏ j, Real.sqrt (X.ptN2 1 s fun _ => a j) / Real.sqrt (X.l2 1 s)
def TrOK (X : PT E) (r1 : ℕ) (a : Fin X.r → Vsp X.dim) : Prop :=
  (∀ j, ((r1 : ℂ) ^ 2) • a j ∈ X.L) ∧
    ∀ x ∈ X.L, ∃ c : Fin X.r → 𝓞 E, ∃ y ∈ X.L, x = ∑ j, act (c j) (((r1 : ℂ) ^ 2) • a j) + (r1 : ℂ) • y
variable (E) in

def exponentP1 (r q : ℕ) : ℝ :=
  1 + ((PT.f E * r : ℕ) : ℝ) * Real.log (1 + 6 * Real.sqrt (((PT.f E * r : ℕ) : ℝ) * q))
variable (E) in

def exponentP3 (r q m : ℕ) : ℝ :=
  r * (exponentP1 E r q + Real.log (2 * (3 * (dstar (E := E) m : ℝ)) ^ dstar (E := E) m) + dstar (E := E) m)
variable (E) in

def etKa0 (m : ℕ) : ℝ := 4 * RR (E := E) * (dstar (E := E) m : ℝ) ^ 2
variable (E) in

def etB (r m r1 : ℕ) : ℝ := 2 * (r1 : ℝ) ^ 4 * ((r * dstar (E := E) m : ℝ) / 4)
variable (E) in

def EtNum (r q m r1 Nc nt : ℕ) (tableLineDegreeTwo : ℝ) : Prop :=
  1 ≤ Nc ∧ 1 ≤ nt ∧
    2 * (r1 : ℝ) ^ 4 * (Real.log ((nt : ℝ) * Nc) + exponentP3 E r q m) +
        etB E r m r1 * (Real.log (etB E r m r1 * etKa0 E m / (2 * Real.pi - 1)) - 1) ≤ tableLineDegreeTwo ∧
    2 * (r1 : ℝ) ^ 4 * (Real.log ((nt : ℝ) * Nc) + r * exponentP1 E r q) ≤ tableLineDegreeTwo
end Torus
variable {D : D7} {T : Top D} (h : LawsP T)
def EtProd (r1 Nc nt : ℕ) : ∀ j i, (recB h.toLawsCore).Cusp j (wEt D j i) → Prop :=
  fun j i η => ∀ σ, GoodEmb T.Q.c σ → ∀ (k : (T.U j σ).Comp)
    (x : ReciprocityTheory.ChartRestriction.G.FD.Frame ((T.U j σ).X k).Ψ D.R.r), x ∈ ((T.U j σ).X k).dom →
    ∃ A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt ((T.U j σ).X k) x, ∃ c : Fin (2 * r1 ^ 4 * i) → Fin nt → ℤ,
      ∃ a : Fin (2 * r1 ^ 4 * i) → Fin nt → Fin A.T.r → ReciprocityTheory.ChartRestriction.G.I2.Vsp A.T.dim,
      (∀ g t, |c g t| ≤ Nc) ∧ (∀ g t, TrOK A.T r1 (a g t)) ∧
      lieFac (T.Q.Dw j) (xiR D) (wtA (wEt D j i)) *
          ((T.U j σ).X k).pnorm (laU (T.U j σ) (wtA (wEt D j i)) (wEt D j i).n k) (rdU (T.U j σ) η.1 k) x ≤
        ∏ g, ∑ t, |(c g t : ℝ)| * thRat A.T A.s (a g t)
def EtParRun (T : Top D) (j DF q m : ℕ) (R0 : ℝ) : Prop :=
  ∀ σ, GoodEmb T.Q.c σ → ∀ (k : (T.U j σ).Comp) (x : ReciprocityTheory.ChartRestriction.G.FD.Frame ((T.U j σ).X k).Ψ D.R.r),
    x ∈ ((T.U j σ).X k).dom → ∀ A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt ((T.U j σ).X k) x,
      ∃ P : ReciprocityTheory.ChartRestriction.G.I2.Par A.T DF, P.q = q ∧ P.R0 = R0 ∧ P.m = m
end Formalism.L2.Pj


