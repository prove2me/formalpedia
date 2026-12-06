-- Prove2me | solution 1 for ssc_d1_recursive_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:04.909418+00:00
-- url     : https://prove2.me/submissions/190b0b22-74ec-44ec-b4b7-7cbf68d22b4a

import Definitions.hex_14.hex_d7.Def_SscSchedule
import Theorems.hex_ba.hex_82.Thm_ssc_d1_numeric_placement
import Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner
import Theorems.hex_b8.hex_4d.Thm_ssc_d1_active_parameters
import Theorems.hex_fd.hex_58.Thm_ssc_d1_packing_parameters


theorem solution (C : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ (s d : ℕ) {A : Type} (G : Ssc.D1.PortNetwork A), s₀≤s →
      G.Valid (Ssc.D1.degreeLimit s) → G.edges*8^d≤C*s →
      (G.edges≤Ssc.D1.leafThreshold s (Nat.clog 2 s) → Ssc.D1.choosePlacement s d G=none) ∧
      (Ssc.D1.leafThreshold s (Nat.clog 2 s)<G.edges →
        ∃ P : Ssc.D1.CallPlacement G, Ssc.D1.choosePlacement s d G=some P ∧ P.Quantitative s d ∧
          G.edges*(2*2^P.a-1)<2^(Ssc.D1.extensionDegree C s)) := by
  classical
  obtain ⟨sPack,pack⟩ := ssc_d1_numeric_placement C hC
  let threshold := max 10000 ((2*Ssc.D1.taperDenominator)^30*C^10)
  refine ⟨max sPack (2^threshold),?_⟩
  intro s d A G hs valid shrink
  refine ⟨fun leaf => by simp [Ssc.D1.choosePlacement,not_lt.mpr leaf],?_⟩
  intro active
  let L := Nat.clog 2 s
  let a := Ssc.D1.packetLogSize L d
  let u := Ssc.D1.phaseWidth L d
  let H := 2*G.edges/((64^a*64^a)*2^a)+1
  let K := Fin H × Ssc.D1.Labels a 64
  have ht : 10000≤threshold := le_max_left .. 
  have lo : 2^threshold≤s := (le_max_right ..).trans hs
  have sPos : 1<s := by
    have small : 2^1≤(2:ℕ)^threshold := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have logLarge : threshold≤L := (Nat.clog_pow 2 threshold (by decide)).symm.le.trans (Nat.clog_monotone 2 lo)
  have bounds := ssc_d1_active_parameters s L G.edges C d hC ((le_max_right ..).trans logLarge) active shrink
  have param := ssc_d1_packing_parameters s L G.edges a (ht.trans logLarge)
    (Nat.pow_pred_clog_lt_self (by decide : 1<2) sPos).le (Nat.le_pow_clog (by decide : 1<2) s) active bounds.2.2.2
  obtain ⟨_,_,room,slotDegree,small,_⟩ := param
  have digit : u≤a := by
    dsimp [a,Ssc.D1.packetLogSize]
    rw [Finset.sum_range_succ]
    change u≤2*(_+u)
    omega
  have width : u≤G.edges := by
    have pos : 0<64^a*64^a := by positivity
    exact digit.trans ((Nat.lt_two_pow_self (n:=a)).le.trans
      ((Nat.le_mul_of_pos_left _ pos).trans room))
  let ends := fun e => (Ssc.D1.portOwner G.leftPort valid.1 e,Ssc.D1.portOwner G.rightPort valid.2.1 e)
  have left := ssc_d1_port_owner G.leftPort valid.1
  have right := ssc_d1_port_owner G.rightPort valid.2.1
  have ld (v) : (Finset.univ.filter (fun e => (ends e).1=v)).card≤Ssc.D1.degreeLimit s :=
    (left.2 v).le.trans (valid.2.2.1 v)
  have rd (v) : (Finset.univ.filter (fun e => (ends e).2=v)).card≤Ssc.D1.degreeLimit s :=
    (right.2 v).le.trans (valid.2.2.2 v)
  obtain ⟨place,inj,groups,size,_,parts⟩ := pack s d G.left G.right G.edges ends ((le_max_left ..).trans hs) active shrink ld rd
  let colors := Ssc.D1.greedyColoring ends (64^a) (by positivity)
  let lv (i : Fin a) v := finFunctionFinEquiv.symm (colors.1 v) i
  let rv (i : Fin a) v := finFunctionFinEquiv.symm (colors.2 v) i
  have lp (i : Fin a) v e (he : e∈G.leftPort v) :
      (Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e)).1=lv i v := by
    rw [groups]
    change lv i (Ssc.D1.portOwner G.leftPort valid.1 e)=lv i v
    rw [(left.1 v e).mpr he]
  have rp (i : Fin a) v e (he : e∈G.rightPort v) :
      (Ssc.D1.tileGroups (fun k : K => k.2 i) (Ssc.D1.tileAt place i.val e)).2=rv i v := by
    rw [groups]
    change rv i (Ssc.D1.portOwner G.rightPort valid.2.1 e)=rv i v
    rw [(right.1 v e).mpr he]
  have shrinkGroup (i : Fin a) g : let T : Ssc.D1.TileLayout K G.edges a 64 := ⟨place,fun k => k.2 i,i⟩
      8*T.edgeCount g≤G.edges := parts i g
  have strict {m : ℕ} (bound : 8*m≤G.edges) : m<G.edges := by
    have pos : 0<G.edges := Nat.zero_lt_of_lt active
    omega
  let P : Ssc.D1.CallPlacement G :=
    ⟨a,u,H,Ssc.D1.degreeLimit s,valid,slotDegree,bounds.2.1,width,digit,place,inj,lv,rv,lp,rp,fun i g => strict (shrinkGroup i g)⟩
  have existsPlan : ∃ P : Ssc.D1.CallPlacement G, P.Quantitative s d := ⟨P,rfl,rfl,rfl,size,small,shrinkGroup⟩
  let selected := existsPlan.choose
  have qual : selected.Quantitative s d := existsPlan.choose_spec
  refine ⟨selected,?_,qual,?_⟩
  · simp only [Ssc.D1.choosePlacement,if_pos active,dif_pos existsPlan,selected]
  · have cap : 2^selected.a≤s :=
      (Nat.le_self_pow (by decide : 1000≠0) _).trans qual.2.2.2.2.1
    have edges : G.edges≤C*s := (Nat.le_mul_of_pos_right _ (by positivity : 0<8^d)).trans shrink
    have x : G.edges*(2*2^selected.a-1)≤2*(C*s)*(s+1) := by
      calc
        _ ≤ (C*s)*(2*(s+1)) := Nat.mul_le_mul edges (by omega)
        _ = _ := by ring
    exact (Nat.lt_succ_of_le x).trans_le (Nat.le_pow_clog (by decide : 1<2) _)
