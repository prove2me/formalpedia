-- Prove2me | solution 1 for LefebvreVariations.ringel_six_edges
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T21:33:33.277556+00:00
-- url     : https://prove2.me/submissions/52eb65ba-143a-4f7d-82ba-29df4e71b12c

import Mathlib


namespace RingelSix

def BIG : ℕ := 1658153926729061790578084686009812780676713428752622875822694028913380750475755939538218321333506852594913115262446242701612781787143617902533052377562283252042476663240647924110418260606862197849986321220554356774933141108175917671284738581426882624191269553029242880508444506755107824370228781318672859577292688917619120170974609133683028544598990095863418421167869960416596181412869326545161060357456160780104363177738738381072000937066239527483137845998624800612570412701365759346443323134514509001138713713156299613911993370784577760395352370868863045662073724707612904057102666082825116160427723318154436453065869997885605742352387655227584089351516658955063505606194781723161938562378788567126731101418230567213390305623880922993038726632376671539828292155526757889308082762249066000683634184537080830081586804800311284723449754198951914306741240053088145159567105044130007230121983508791807987734541074107835021580475707211736495382290793201528820802535613800315490814682763293144023063766653805561045011031708165680916428494426742025927679080555026891041865464693885605068536393726060266600685937497776896712511783559602097748254744681890131216348574869524089748669750799884615355066681277065217294005553479799998217777578871965370225587191740583657014954847405272398036581799998499484237728108475457932281716868763660052473685189804999609611271603399754890716802691691832323783543327866392454772263647885336084300326974127606218673374204416434720023453966021337698132819164264721697850173863450831552473293612812431478995006228015462309043223849993354236433127143645671230498635003910446916245856859528736439136685775442179658120951676906128371594734495172172975006089817215036761125582421480755111866889784860832578984012320321111130065454262988414691812881452707361306873663717725622282949656114074441654716924810451015400619775398916840107901916377192060981662922046951546512723284845787089910544598336830324723237073084878975906452783591119758190760688398766314727457877581149995597337151282728820300655664293178038974839716576287936026871775336580245645555402561479129300641500077436979361441817867328619463772816466978676614042979559957098626664305849025003243555764611583331094737664637461704596960330407938468037018124438798230498146570736742069892087345945163496228185702850068831350784083616378045683988518378162445712536069886408166459202110925842234389273746099729330302230604483400614215318195420459067231487479687515285047998912886260185227584789450202393702578366975764295418139275778539148835106978932652208785682819113694627673029706926354173918067123716162970047569534865633922554597294992101473608825290436261920197998292874462364801327870755100181175136373919674690261211270857040119206357534113043033978445321484202271940296614694051639508145024517965663553866177784268847265555447591407949602476831544409636996902449127669464320349383020150139152412120279244585918281331173658013814153000275233232360239766328215472004481079681675251601538358863663386474045899470097693100507892670840271135349445340442502117337135507091861267130161028122297122438816505603478238191317817490293922247787887845394168906739117623651928801681292228443589182226751348951700956264484398710481965959328407804464741309822291795891259403889211423697904128976679549571720484767611924587951598482813540549381359151650480319895033895119051623362679300172167410119074163902746344928607143204416426035246137862942288602686279860594155765589765814633675147644863578304463103795053362462260973997077566124970167072071379706706217911311124640611433630009840805024549435595312254560145736067983264752014289195190282532974796411104361112797494923989521820125050658485667594222731928146615505261742352420402024679341538957089088195433138088862549315649265359413118320118997545116906736627629791824156031912435593936581750858936595157326212054713816584363849765975984043138023602181487154100303634220715299093536269273214826219723857581749687247818769002240902370477099433530298645345382943450437201432030110768376996446232962914640852781842640075193345790569335330950382838860307605178142224069171108495345020210574423810878793832945931889769930303640110170993771108671937282069516620516471806942136203491744531882072706053656842083319483048351760669322140698495983451847027730899448037605480277740575523256604972989138723536359807827972780799634704845848200017771752674490769536680982512849149431456185643209776083069044473421364212099106764528434403355940541426582014683635567029404437025493052472021588346570807580194717426307611033580241688795700446856

def code (a2 a3 a4 a5 a6 : ℕ) : ℕ :=
  BIG / 8 ^ (7 * (a2 + 2 * (a3 + 3 * (a4 + 4 * (a5 + 5 * a6))))) % 2097152

def Dl (Q h : ℕ → ℕ) (c : ℕ) : ℕ := h c - h (Q c) + (h (Q c) - h c)

def GoodN (Q h : ℕ → ℕ) : Prop :=
  (∀ v < 7, h v < 7) ∧ (∀ v < 7, ∀ w < 7, h v = h w → v = w) ∧
  (∀ c < 7, ∀ c' < 7, c ≠ 0 → c' ≠ 0 → Dl Q h c = Dl Q h c' → c = c') ∧
  (∀ c < 7, c ≠ 0 → 1 ≤ Dl Q h c) ∧
  (∀ d < 7, d ≠ 0 → ∃ c < 7, c ≠ 0 ∧ Dl Q h c = d)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
instance (Q h : ℕ → ℕ) : Decidable (GoodN Q h) := by
  unfold GoodN Dl; infer_instance

theorem table : ∀ a2 < 2, ∀ a3 < 3, ∀ a4 < 4, ∀ a5 < 5, ∀ a6 < 6,
    GoodN (fun c => [0, 0, a2, a3, a4, a5, a6].getD c 0)
      (fun v => code a2 a3 a4 a5 a6 / 8 ^ v % 8) := by
  decide +kernel

open SimpleGraph

def F (g : Fin 7 → ℕ) (i : Fin 13) (v : Fin 7) : Fin 13 := ⟨(g v + i.val) % 13, Nat.mod_lt _ (by norm_num)⟩

theorem key0 (T : SimpleGraph (Fin 7)) (g : Fin 7 → ℕ) (hlt : ∀ v, g v < 7)
    (huniq : ∀ u v u' v', T.Adj u v → T.Adj u' v' → g u < g v → g u' < g v' →
      g v - g u = g v' - g u' → u = u' ∧ v = v')
    (i j : Fin 13) (u v u' v' : Fin 7) (h1 : T.Adj u v) (h2 : T.Adj u' v')
    (o1 : g u < g v) (o2 : g u' < g v')
    (he : s(F g i u, F g i v) = s(F g j u', F g j v')) : i = j := by
  have := hlt u; have := hlt v; have := hlt u'; have := hlt v'
  have hi := i.isLt; have hj := j.isLt
  rcases Sym2.eq_iff.1 he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [F, Fin.ext_iff] at ha hb
    obtain ⟨rfl, rfl⟩ := huniq u v u' v' h1 h2 o1 o2 (by omega)
    ext; omega
  · simp only [F, Fin.ext_iff] at ha hb
    omega

theorem key (T : SimpleGraph (Fin 7)) (g : Fin 7 → ℕ) (hlt : ∀ v, g v < 7)
    (hinj : ∀ v w, g v = g w → v = w)
    (huniq : ∀ u v u' v', T.Adj u v → T.Adj u' v' → g u < g v → g u' < g v' →
      g v - g u = g v' - g u' → u = u' ∧ v = v')
    (i j : Fin 13) (u v u' v' : Fin 7) (h1 : T.Adj u v) (h2 : T.Adj u' v')
    (he : s(F g i u, F g i v) = s(F g j u', F g j v')) : i = j := by
  have n1 : g u ≠ g v := fun h => h1.ne (hinj _ _ h)
  have n2 : g u' ≠ g v' := fun h => h2.ne (hinj _ _ h)
  rcases lt_or_gt_of_ne n1 with o1 | o1 <;> rcases lt_or_gt_of_ne n2 with o2 | o2
  · exact key0 T g hlt huniq i j u v u' v' h1 h2 o1 o2 he
  · exact key0 T g hlt huniq i j u v v' u' h1 h2.symm o1 o2 (he.trans Sym2.eq_swap)
  · exact key0 T g hlt huniq i j v u u' v' h1.symm h2 o1 o2 (Sym2.eq_swap.trans he)
  · exact key0 T g hlt huniq i j v u v' u' h1.symm h2.symm o1 o2
      (Sym2.eq_swap.trans (he.trans Sym2.eq_swap))

theorem rosa (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj] (g : Fin 7 → ℕ) (hlt : ∀ v, g v < 7)
    (hinj : ∀ v w, g v = g w → v = w)
    (huniq : ∀ u v u' v', T.Adj u v → T.Adj u' v' → g u < g v → g u' < g v' →
      g v - g u = g v' - g u' → u = u' ∧ v = v')
    (hcov : ∀ d, 1 ≤ d → d ≤ 6 → ∃ u v, T.Adj u v ∧ g u < g v ∧ g v - g u = d) :
    ∃ (decomp : Fin 13 → Finset (Sym2 (Fin 13))),
      (∀ i, decomp i ⊆ (⊤ : SimpleGraph (Fin 13)).edgeFinset) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin 13)).edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin 7 → Fin 13, Function.Injective f ∧
        ∀ e : Sym2 (Fin 7), e ∈ T.edgeFinset → Sym2.map f e ∈ decomp i := by
  have finj : ∀ i, Function.Injective (F g i) := by
    intro i a b hab
    simp only [F, Fin.ext_iff] at hab
    have := hlt a; have := hlt b
    exact hinj _ _ (by omega)
  refine ⟨fun i => T.edgeFinset.image (Sym2.map (F g i)), ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    induction e0 using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he0
      simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, top_adj]
      exact fun h => he0.ne (finj i h)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, top_adj] at he
      have hxy : x.val ≠ y.val := fun h => he (Fin.ext h)
      have hx := x.isLt; have hy := y.isLt
      have ex : ∃ i, s(x, y) ∈ T.edgeFinset.image (Sym2.map (F g i)) := by
        by_cases hc : (x.val + 13 - y.val) % 13 ≤ 6
        · obtain ⟨u, v, ha, o, hd⟩ := hcov ((x.val + 13 - y.val) % 13) (by omega) hc
          refine ⟨⟨(y.val + 13 - g u) % 13, Nat.mod_lt _ (by norm_num)⟩,
            Finset.mem_image.2 ⟨s(v, u), by simpa [mem_edgeFinset] using ha.symm, ?_⟩⟩
          have := hlt u; have := hlt v
          simp only [Sym2.map_mk, F, Sym2.eq_iff, Fin.ext_iff]
          left; constructor <;> omega
        · obtain ⟨u, v, ha, o, hd⟩ := hcov (13 - (x.val + 13 - y.val) % 13) (by omega) (by omega)
          refine ⟨⟨(x.val + 13 - g u) % 13, Nat.mod_lt _ (by norm_num)⟩,
            Finset.mem_image.2 ⟨s(u, v), by simpa [mem_edgeFinset] using ha, ?_⟩⟩
          have := hlt u; have := hlt v
          simp only [Sym2.map_mk, F, Sym2.eq_iff, Fin.ext_iff]
          left; constructor <;> omega
      obtain ⟨i, hi⟩ := ex
      refine ⟨i, hi, fun j hj => ?_⟩
      obtain ⟨e1, he1, h1⟩ := Finset.mem_image.1 hi
      obtain ⟨e2, he2, h2⟩ := Finset.mem_image.1 hj
      induction e1 using Sym2.ind with
      | _ u v =>
        induction e2 using Sym2.ind with
        | _ u' v' =>
          rw [mem_edgeFinset, mem_edgeSet] at he1 he2
          simp only [Sym2.map_mk] at h1 h2
          exact key T g hlt hinj huniq j i u' v' u v he2 he1 (h2.trans h1.symm)
  · intro i
    exact ⟨F g i, finj i, fun e he => Finset.mem_image_of_mem _ he⟩

theorem tree_struct (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ (τ : Equiv.Perm (Fin 7)) (q : Fin 7 → Fin 7), (∀ c, c ≠ 0 → q c < c) ∧
      (∀ c, c ≠ 0 → T.Adj (τ c) (τ (q c))) ∧
      (∀ u v, T.Adj u v → ∃ c, c ≠ 0 ∧ ((τ c = u ∧ τ (q c) = v) ∨ (τ c = v ∧ τ (q c) = u))) := by
  have hc := hT.connected
  have hpar : ∀ v : Fin 7, v ≠ 0 → ∃ w, T.Adj v w ∧ T.dist w 0 < T.dist v 0 := by
    intro v hv
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v 0
    cases p with
    | nil => exact absurd rfl hv
    | cons h q =>
      refine ⟨_, h, ?_⟩
      have := dist_le q
      simp only [Walk.length_cons] at hp
      omega
  choose! p hpA hpD using hpar
  set dd : Fin 7 → ℕ := fun v => T.dist v 0 with hdd
  set τ := Tuple.sort dd
  have hmono := Tuple.monotone_sort dd
  have hd0 : ∀ v, T.dist v 0 = 0 ↔ v = 0 := fun v => hc.dist_eq_zero_iff
  have hτ0 : τ 0 = 0 := by
    have h1 : dd (τ 0) ≤ dd (τ (τ.symm 0)) := hmono (Fin.zero_le _)
    simp only [Equiv.apply_symm_apply, hdd, dist_self] at h1
    exact (hd0 _).1 (by omega)
  have hτne : ∀ c, c ≠ 0 → τ c ≠ 0 := fun c hc0 h => hc0 (τ.injective (h.trans hτ0.symm))
  refine ⟨τ, fun c => τ.symm (p (τ c)), ?_, ?_, ?_⟩
  · intro c hc0
    by_contra hle
    rw [not_lt] at hle
    have h1 : dd (τ c) ≤ dd (τ (τ.symm (p (τ c)))) := hmono hle
    simp only [Equiv.apply_symm_apply, hdd] at h1
    have := hpD _ (hτne c hc0)
    omega
  · intro c hc0
    simpa using hpA _ (hτne c hc0)
  · -- the 6 parent edges are all edges
    set P := (Finset.univ.filter (fun v : Fin 7 => v ≠ 0)).image (fun v => s(v, p v)) with hP
    have hsub : P ⊆ T.edgeFinset := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simpa [mem_edgeFinset] using hpA v hv
    have hcardP : P.card = 6 := by
      rw [hP, Finset.card_image_of_injOn]
      · decide
      · intro v hv w hw hvw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
        rcases Sym2.eq_iff.1 hvw with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · have a := hpD v hv; have b := hpD w hw
          rw [← h1] at b; rw [h2] at a
          omega
    have hcardT : T.edgeFinset.card = 6 := by
      have := hT.card_edgeFinset; simp at this; omega
    have hEq : P = T.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro u v huv
    have : s(u, v) ∈ P := hEq ▸ (mem_edgeFinset.2 huv)
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨τ.symm x, fun h => hx (by simpa [hτ0] using congrArg τ h), ?_⟩
    simp only [Equiv.apply_symm_apply]
    rcases Sym2.eq_iff.1 hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

theorem main (T : SimpleGraph (Fin 7)) [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ (decomp : Fin 13 → Finset (Sym2 (Fin 13))),
      (∀ i, decomp i ⊆ (⊤ : SimpleGraph (Fin 13)).edgeFinset) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin 13)).edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin 7 → Fin 13, Function.Injective f ∧
        ∀ e : Sym2 (Fin 7), e ∈ T.edgeFinset → Sym2.map f e ∈ decomp i := by
  obtain ⟨τ, q, hq, hA, hB⟩ := tree_struct T hT
  have b : ∀ c : Fin 7, c ≠ 0 → (q c).val < c.val := fun c hc => hq c hc
  have b1 := b 1 (by decide); have b2 := b 2 (by decide); have b3 := b 3 (by decide)
  have b4 := b 4 (by decide); have b5 := b 5 (by decide); have b6 := b 6 (by decide)
  obtain ⟨g1, g2, g3, g4, g5⟩ := table (q 2).val b2 (q 3).val b3 (q 4).val b4 (q 5).val b5
    (q 6).val b6
  set Qn : ℕ → ℕ := fun c => [0, 0, (q 2).val, (q 3).val, (q 4).val, (q 5).val, (q 6).val].getD c 0
  set hn : ℕ → ℕ := fun v => code (q 2).val (q 3).val (q 4).val (q 5).val (q 6).val / 8 ^ v % 8
  have hQ : ∀ c : Fin 7, c ≠ 0 → Qn c.val = (q c).val := by
    intro c hc
    fin_cases c <;> simp [Qn] at hc ⊢
    omega
  have hD : ∀ c : Fin 7, c ≠ 0 →
      Dl Qn hn c.val = hn c.val - hn (q c).val + (hn (q c).val - hn c.val) := by
    intro c hc; simp only [Dl, hQ c hc]
  set g : Fin 7 → ℕ := fun v => hn (τ.symm v).val with hg
  have gτ : ∀ c, g (τ c) = hn c.val := by intro c; simp [hg]
  have hne : ∀ c : Fin 7, c ≠ 0 → hn c.val ≠ hn (q c).val := by
    intro c hc h; have := g4 c.val c.isLt (fun h => hc (Fin.ext h)); rw [hD c hc] at this
    omega
  apply rosa T g (fun v => g1 _ (τ.symm v).isLt)
  · intro v w h
    exact τ.symm.injective (Fin.ext (g2 _ (τ.symm v).isLt _ (τ.symm w).isLt h))
  · intro u v u' v' h1 h2 o1 o2 hd
    obtain ⟨c, hc, hcuv⟩ := hB u v h1
    obtain ⟨c', hc', hcuv'⟩ := hB u' v' h2
    have hcc : c = c' := by
      have e1 := hD c hc; have e2 := hD c' hc'
      have := g3 c.val c.isLt c'.val c'.isLt (fun h => hc (Fin.ext h))
        (fun h => hc' (Fin.ext h))
      apply Fin.ext; apply this; rw [e1, e2]
      rcases hcuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcuv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [gτ] at o1 o2 hd <;> omega
    subst hcc
    rcases hcuv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcuv' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨h3, h4⟩
    · rw [← h3, ← h4] at o2; omega
    · rw [← h3, ← h4] at o2; omega
    · exact ⟨h4, h3⟩
  · intro d hd1 hd6
    obtain ⟨c', hc'7, hc'0, hcd⟩ := g5 d (by omega) (by omega)
    set c : Fin 7 := ⟨c', hc'7⟩
    have hc : c ≠ 0 := fun h => hc'0 (by simpa [c, Fin.ext_iff] using h)
    have e : hn c.val - hn (q c).val + (hn (q c).val - hn c.val) = d := (hD c hc).symm.trans hcd
    have hadj := hA c hc
    have k1 := gτ c; have k2 := gτ (q c)
    rcases lt_or_gt_of_ne (hne c hc) with o | o
    · exact ⟨τ c, τ (q c), hadj, by rw [k1, k2]; exact o, by rw [k1, k2]; omega⟩
    · exact ⟨τ (q c), τ c, hadj.symm, by rw [k1, k2]; exact o,
        by rw [k1, k2]; omega⟩

end RingelSix

theorem solution (T : SimpleGraph (Fin (6 + 1))) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∃ (decomp : Fin (2 * 6 + 1) → Finset (Sym2 (Fin (2 * 6 + 1)))),
      let KN : SimpleGraph (Fin (2 * 6 + 1)) := ⊤
      (∀ i, decomp i ⊆ KN.edgeFinset) ∧
      (∀ e ∈ KN.edgeFinset, ∃! i, e ∈ decomp i) ∧
      ∀ i, ∃ f : Fin (6 + 1) → Fin (2 * 6 + 1),
        Function.Injective f ∧
        ∀ e : Sym2 (Fin (6 + 1)), e ∈ T.edgeFinset →
          Sym2.map f e ∈ decomp i :=
  RingelSix.main T hT
