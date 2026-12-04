-- Prove2me | Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
-- name    : Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:31:23.440322+00:00
-- url     : https://prove2.me/theorems/5eae3efb-ccf2-5358-8063-7d951387876f
-- title:
--   Exists Chosen Extremal Vector
-- statement:
--   Definitions and structural lemmas for Exists Chosen Extremal Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Idx
variable {n : ℕ} (ε : Fin n → Bool)
def negS : Finset (Fin n) := Finset.univ.filter fun a => ε a = false
def nNeg : ℕ := (negS ε).card
def revOn : Equiv.Perm {a // a ∈ negS ε} :=
  (((negS ε).orderIsoOfFin rfl).toEquiv.symm.trans Fin.revPerm).trans ((negS ε).orderIsoOfFin rfl).toEquiv
def revNeg : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (revOn ε)
def arr (q : ℕ) (c : Fin n) : Fin n :=
  if h : (c : ℕ) < q then ⟨n - 1 - c, by have := c.2; omega⟩ else ⟨c - q, by have := c.2; omega⟩
variable {ε}
end Idx
section Ext
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
def extWt (τ : D.what₂.Tau) : Fin V.rank → ℝ := fun a => Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ) (revNeg (M.ε τ) a)
def IsExtVec (v : M.Vec) : Prop :=
  ∀ τ, ‖(v τ : M.H τ)‖ = 1 ∧ v τ ∈ lowT M τ ∧ IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) (extWt M τ) (v τ : M.H τ)
def ExtLine : Prop :=
  ∀ v v', IsExtVec M v → IsExtVec M v' → ∀ τ, ∃ c : ℂ, ‖c‖ = 1 ∧ v' τ = c • v τ
def LowSm : Prop := ∀ τ, lowKSub (M.ε τ) (M.lam τ) (M.σ τ) ≤ M.sm τ
def x0Mat (τ : D.what₂.Tau) : Matrix (Fin V.rank) (Fin V.rank) ℂ := (onb M τ).submatrix id (arr (nNeg (M.ε τ)))
end Ext
section ExtEx
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
def pM (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix π id
end ExtEx
section Base
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {r : ℕ} {Comp : Type} {X : Comp → Data D.host.E r}
def FrAt {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (θ : InfFam D) (hr : V.rank = r)
    (dict : GA D V → Σ k, Frame (X k).Ψ r) (γ h : GA D V) : Prop :=
  ∀ (ρ : D.what₂.Tau) (τ : (X (dict h).1).Ψ), τ.1 = tauE D ρ →
    mat (dict h).2 τ = Matrix.reindex (finCongr hr) (finCongr hr) (archM V (θ ρ) (γ * h) * x0Mat M ρ)
def BaseFr {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (θ : InfFam D) (hr : V.rank = r)
    (dict : GA D V → Σ k, Frame (X k).Ψ r) : Prop :=
  (∀ k (τ : D.host.E →+* ℂ), τ ∈ (X k).Ψ ↔ ∃ ρ, τ = tauE D ρ) ∧ (∀ k ρ, (X k).p0 = nNeg (M.ε ρ)) ∧
    ∀ h, ∃ γ ∈ GQ V, FrAt M θ hr dict γ h ∧ ∀ u ∈ GinfC V, ∃ γ' ∈ (X (dict h).1).Γ, ∃ x : Frame (X (dict h).1).Ψ r,
      dict (h * u) = ⟨(dict h).1, lact γ' x⟩ ∧ ∀ (ρ : D.what₂.Tau) (τ : (X (dict h).1).Ψ), τ.1 = tauE D ρ →
        mat x τ = Matrix.reindex (finCongr hr) (finCongr hr) (archM V (θ ρ) (γ * h * u) * x0Mat M ρ)
def IsModelBaseFrameFamily {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (hr : V.rank = r)
    (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ ρ, x₀ (tauE D ρ) = Matrix.reindex (finCongr hr) (finCongr hr) (x0Mat M ρ)
def castDict {Y : Type} {V W : HSp D} (hV : V = W) (dict : GA D V → Y) : GA D W → Y :=
  fun g => dict (cast (congrArg (GA D) hV.symm) g)
end Base
section Collected
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
theorem rank_Wc (i : Fin D.R.m) : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
def ExtremalVectorPairsToDelta (i : Fin D.R.m) (v : (R.MW i (sg0 D A)).Vec) : Prop :=
  ∃ (u : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) (w : (R.cV i).W), (∀ ρ, (u ρ : (R.MW i (sg0 D A)).sm ρ) = v ρ) ∧ ‖w‖ = 1 ∧
    R.ioP i (PiTensorProduct.tprod ℂ u) w = RealDat.Delta i
def IsChosenExtremalVector (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (v : (R.MW i σ).Vec) : Prop :=
  IsExtVec (R.MW i σ) v ∧ ∀ h : σ = sg0 D A, (∃ u, IsExtVec (R.MW i (sg0 D A)) u ∧ ExtremalVectorPairsToDelta R i u) → ExtremalVectorPairsToDelta R i (h ▸ v)
def IoExt : Prop := ∀ i, ∃ u, IsExtVec (R.MW i (sg0 D A)) u ∧ ExtremalVectorPairsToDelta R i u
open Classical in

def v0 (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) : (R.MW i σ).Vec :=
  if h : ∃ v, IsChosenExtremalVector R i σ v then h.choose else 0
def JConj : Prop :=
  ∀ i (σ : D.what₂.LL →+* ℂ) (x y : Fin (R.nW i) → D.what₂.LL),
    ⟪(R.FW i).j ((starRingEnd ℂ).comp σ) x, (R.FW i).j ((starRingEnd ℂ).comp σ) y⟫_ℂ =
      starRingEnd ℂ ⟪(R.FW i).j σ x, (R.FW i).j σ y⟫_ℂ
end Collected
def BaseFrT {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
    (T : Core D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) : Prop :=
  ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), GoodEmb T.Q.c (σ.comp (algebraMap T.Q.c.F D.what₂.LL)) →
    ∀ hV : T.V ((i : ℕ) + 1) (σ.comp (algebraMap T.Q.c.F D.what₂.LL)) = Wc D i,
      BaseFr (R.MW i σ) R.θ (rank_Wc i)
        (castDict hV (T.dict ((i : ℕ) + 1) (σ.comp (algebraMap T.Q.c.F D.what₂.LL))))
end Formalism.IndefR.FWT


